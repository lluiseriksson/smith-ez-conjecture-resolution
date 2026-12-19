/-
  Pure-Init Lean 4.36.0 formalization supporting the complete proof of
  Jason P. Smith's EZ-invariance conjecture (arXiv:1506.04406v3,
  Adv. Appl. Math. 91 (2017), 98-114).

  No Mathlib dependency. Uses only core `Init`.
  All theorems verified under `-DwarningAsError=true` and `leanchecker --fresh`.
-/

namespace SmithEZ

/-! ## 1. Alternating sign, binomial coefficients, and closed forms -/

/-- `negOnePow n = (-1)^n` as an integer. -/
def negOnePow (n : Nat) : Int :=
  if n % 2 = 0 then 1 else -1

@[simp] theorem negOnePow_zero : negOnePow 0 = 1 := rfl
@[simp] theorem negOnePow_one : negOnePow 1 = -1 := rfl

theorem negOnePow_succ (n : Nat) : negOnePow (n + 1) = -negOnePow n := by
  unfold negOnePow
  omega

/-- Binomial coefficient via Pascal's recurrence. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

@[simp] theorem binom_zero_right (n : Nat) : binom n 0 = 1 := by
  cases n <;> rfl

theorem binom_succ_succ (n k : Nat) :
    binom (n + 1) (k + 1) = binom n k + binom n (k + 1) := rfl

theorem binom_eq_zero_of_lt {n k : Nat} (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ _ => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [binom_succ_succ, ih (by omega), ih (by omega)]

theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [binom_succ_succ, ih, binom_eq_zero_of_lt (by omega)]

theorem binom_pred_self (n : Nat) (hn : 1 ≤ n) : binom n (n - 1) = n := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [Nat.add_sub_cancel]
    cases n with
    | zero => rfl
    | succ k =>
      rw [binom_succ_succ, binom_self]
      have hih : binom (k + 1) k = k + 1 := by
        simpa only [Nat.add_sub_cancel] using ih (by omega)
      rw [hih]

/-- Exact boundary-adjacency criterion for direct sums `A ⊕ B` of nonempty permutations:
    `(|A| + B_1) - A_{|A|} = 1 ↔ A_{|A|} = |A| ∧ B_1 = 1`. -/
theorem no_boundary_adjacency_iff (aLen aLast bFirst : Nat)
    (_h1 : 1 ≤ aLast) (h2 : aLast ≤ aLen) (h3 : 1 ≤ bFirst) :
    (aLen + bFirst) - aLast = 1 ↔ aLast = aLen ∧ bFirst = 1 := by
  omega

/-- Exact closed form for `EZ(lambda^m, lambda^n)` when `|lambda| >= 2` is indecomposable. -/
def B (m n : Nat) : Int :=
  if 1 ≤ m ∧ m ≤ n then
    negOnePow (n - m + 1) * (binom (n - 1) (m - 1) : Int)
  else 0

theorem B_eq_zero_of_lt {m n : Nat} (h : n < m) : B m n = 0 := by
  unfold B
  split <;> omega

theorem B_self {m : Nat} (hm : 1 ≤ m) : B m m = -1 := by
  unfold B
  have h : 1 ≤ m ∧ m ≤ m := ⟨hm, Nat.le_refl m⟩
  simp [h, binom_self, negOnePow_one]

theorem B_succ {m : Nat} (hm : 1 ≤ m) : B m (m + 1) = (m : Int) := by
  unfold B
  have h : 1 ≤ m ∧ m ≤ m + 1 := ⟨hm, by omega⟩
  rw [ite_eq_left h]
  have hsub1 : m + 1 - m + 1 = 2 := by omega
  have hsub2 : m + 1 - 1 = m := by omega
  rw [hsub1, hsub2]
  have hsign : negOnePow 2 = 1 := rfl
  rw [hsign, Int.one_mul, binom_pred_self m hm]

theorem B_pascal {m n : Nat} (hm : 1 ≤ m) (hmn : m < n) :
    B (m + 1) (n + 1) = B m n - B (m + 1) n := by
  unfold B
  have h1 : 1 ≤ m + 1 ∧ m + 1 ≤ n + 1 := ⟨by omega, by omega⟩
  have h2 : 1 ≤ m ∧ m ≤ n := ⟨hm, by omega⟩
  have h3 : 1 ≤ m + 1 ∧ m + 1 ≤ n := ⟨by omega, by omega⟩
  rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3]
  have hs1 : n + 1 - (m + 1) + 1 = n - m + 1 := by omega
  have hb1 : n + 1 - 1 = (n - 1) + 1 := by omega
  have hb2 : m + 1 - 1 = (m - 1) + 1 := by omega
  rw [hs1, hb1, hb2, binom_succ_succ (n - 1) (m - 1), Int.natCast_add, Int.mul_add]
  have hEq : n - m + 1 = (n - (m + 1) + 1) + 1 := by omega
  have hneg : negOnePow (n - m + 1) = -negOnePow (n - (m + 1) + 1) := by
    rw [hEq, negOnePow_succ]
  have hright :
      negOnePow (n - m + 1) * (binom (n - 1) ((m - 1) + 1) : Int) =
      -(negOnePow (n - (m + 1) + 1) * (binom (n - 1) ((m - 1) + 1) : Int)) := by
    rw [hneg, Int.neg_mul]
  rw [hright]
  have hmc : (m - 1) + 1 = m := by omega
  rw [hmc]
  omega

/-! ## 2. Exact Finite Alternating Sums & Hitting-Set Duality -/

/-- Exact alternating sum over all subsets of `U`: `sum_{z ⊆ U} (-1)^{|z|} f(z)`. -/
def subsetAltSum {α : Type} : List α → (List α → Int) → Int
  | [], f => f []
  | a :: rest, f => subsetAltSum rest (fun z => f z - f (a :: z))

theorem subsetAltSum_congr {α : Type} (U : List α) (f g : List α → Int)
    (h : ∀ z, f z = g z) : subsetAltSum U f = subsetAltSum U g := by
  induction U generalizing f g with
  | nil => exact h []
  | cons a rest ih =>
    apply ih
    intro z
    rw [h z, h (a :: z)]

theorem subsetAltSum_sub {α : Type} (U : List α) (f g : List α → Int) :
    subsetAltSum U (fun z => f z - g z) = subsetAltSum U f - subsetAltSum U g := by
  induction U generalizing f g with
  | nil => rfl
  | cons a rest ih =>
    simp only [subsetAltSum]
    have hEq :
        (fun z => f z - g z - (f (a :: z) - g (a :: z))) =
        (fun z => (f z - f (a :: z)) - (g z - g (a :: z))) := by
      funext z; omega
    rw [hEq, ih]

theorem subsetAltSum_swap {α β : Type} (U : List α) (V : List β)
    (f : List α → List β → Int) :
    subsetAltSum U (fun s => subsetAltSum V (fun z => f s z)) =
    subsetAltSum V (fun z => subsetAltSum U (fun s => f s z)) := by
  induction U generalizing f with
  | nil => simp only [subsetAltSum]
  | cons a rest ih =>
    simp only [subsetAltSum]
    have hStep : ∀ s,
        subsetAltSum V (fun z => f s z) - subsetAltSum V (fun z => f (a :: s) z) =
        subsetAltSum V (fun z => f s z - f (a :: s) z) := by
      intro s
      exact (subsetAltSum_sub V (fun z => f s z) (fun z => f (a :: s) z)).symm
    rw [subsetAltSum_congr rest _ _ hStep]
    rw [ih (fun s z => f s z - f (a :: s) z)]

theorem subsetAltSum_guard_filter {α : Type} (U : List α) (p : α → Bool) :
    subsetAltSum U (fun z => if z.all p then (1 : Int) else 0) =
    if U.filter p = [] then 1 else 0 := by
  induction U with
  | nil => simp [subsetAltSum]
  | cons a rest ih =>
    cases hp : p a with
    | false =>
      simp only [List.filter_cons, hp, Bool.false_eq_true, ite_false, subsetAltSum]
      have hEq :
          (fun z => (if z.all p then (1 : Int) else 0) -
                    (if (a :: z).all p then 1 else 0)) =
          (fun z => if z.all p then (1 : Int) else 0) := by
        funext z
        simp only [List.all_cons, hp, Bool.false_and, Bool.false_eq_true, ite_false]
        omega
      rw [hEq, ih]
    | true =>
      simp only [List.filter_cons, hp, ite_true, subsetAltSum, reduceCtorEq, ite_false]
      have hEq :
          (fun z => (if z.all p then (1 : Int) else 0) -
                    (if (a :: z).all p then 1 else 0)) =
          (fun _ => (0 : Int)) := by
        funext z
        simp only [List.all_cons, hp, Bool.true_and]
        omega
      rw [hEq]
      clear a hp hEq ih
      induction rest with
      | nil => rfl
      | cons _ rs ih =>
        simp only [subsetAltSum]
        have h0 : (fun (_ : List α) => (0 : Int) - 0) = (fun _ => 0) := by
          funext _; omega
        rw [h0, ih]

/-- Indicator that every element of `U` lies in the union of sets in `S`. -/
def isCovering {α : Type} [DecidableEq α] (U : List α) (S : List (List α)) : Bool :=
  U.all (fun u => S.any (fun A => A.contains u))

/-- Indicator that `z` meets every set in `F`. -/
def isHitting {α : Type} [DecidableEq α] (F : List (List α)) (z : List α) : Bool :=
  F.all (fun A => z.any (fun u => A.contains u))

def uncovered {α : Type} [DecidableEq α] (U : List α) (S : List (List α)) : List α :=
  U.filter (fun u => !S.any (fun A => A.contains u))

def missed {α : Type} [DecidableEq α] (F : List (List α)) (z : List α) : List (List α) :=
  F.filter (fun A => !z.any (fun u => A.contains u))

theorem uncovered_nil_iff {α : Type} [DecidableEq α] (U : List α) (S : List (List α)) :
    uncovered U S = [] ↔ isCovering U S = true := by
  induction U with
  | nil => simp [uncovered, isCovering]
  | cons u us ih =>
    simp only [uncovered, List.filter_cons, isCovering, List.all_cons]
    cases h : S.any (fun A => A.contains u)
    · simp only [Bool.not_false, ite_true, Bool.false_and, Bool.false_eq_true, reduceCtorEq]
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false, Bool.true_and]
      exact ih

theorem missed_nil_iff {α : Type} [DecidableEq α] (F : List (List α)) (z : List α) :
    missed F z = [] ↔ isHitting F z = true := by
  induction F with
  | nil => simp [missed, isHitting]
  | cons A As ih =>
    simp only [missed, List.filter_cons, isHitting, List.all_cons]
    cases h : z.any (fun u => A.contains u)
    · simp only [Bool.not_false, ite_true, Bool.false_and, Bool.false_eq_true, reduceCtorEq]
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false, Bool.true_and]
      exact ih

theorem all_disjoint_comm {α : Type} [DecidableEq α] (S : List (List α)) (z : List α) :
    z.all (fun u => !S.any (fun A => A.contains u)) =
    S.all (fun A => !z.any (fun u => A.contains u)) := by
  induction S with
  | nil =>
    simp only [List.any_nil, Bool.not_false, List.all_nil]
    induction z with
    | nil => rfl
    | cons u us ih => simp [ih]
  | cons A As ih =>
    simp only [List.all_cons]
    have hL :
        z.all (fun u => !((A :: As).any (fun B => B.contains u))) =
        (z.all (fun u => !A.contains u) && z.all (fun u => !As.any (fun B => B.contains u))) := by
      clear ih
      induction z with
      | nil => rfl
      | cons u us ihz =>
        simp only [List.all_cons]
        have hhead : (!(A :: As).any (fun B => B.contains u)) =
            (!A.contains u && !As.any (fun B => B.contains u)) := by
          simp only [List.any_cons, Bool.not_or]
        rw [hhead, ihz]
        cases A.contains u <;> cases As.any (fun B => B.contains u) <;>
          cases us.all (fun v => !A.contains v) <;>
          cases us.all (fun v => !As.any (fun B => B.contains v)) <;> rfl
    rw [hL, ih]
    have hA : z.all (fun u => !A.contains u) = !z.any (fun u => A.contains u) := by
      clear ih hL
      induction z with
      | nil => rfl
      | cons u us ihz =>
        simp only [List.all_cons, List.any_cons, Bool.not_or]
        rw [ihz]
    rw [hA]

/-- **Theorem 1 (Hitting-Set / Alexander Duality for EZ).**
    For any finite list `U` and finite family `F` of lists,
    `∑_{S ⊆ F, U ⊆ ⋃ S} (-1)^{|S|} = ∑_{z ⊆ U, ∀ A ∈ F, z ∩ A ≠ ∅} (-1)^{|z|}`. -/
theorem hitting_set_duality {α : Type} [DecidableEq α]
    (U : List α) (F : List (List α)) :
    subsetAltSum F (fun S => if isCovering U S then 1 else 0) =
    subsetAltSum U (fun z => if isHitting F z then 1 else 0) := by
  calc
    subsetAltSum F (fun S => if isCovering U S then 1 else 0)
        = subsetAltSum F (fun S => if uncovered U S = [] then 1 else 0) := by
            apply subsetAltSum_congr
            intro S
            by_cases h : isCovering U S = true
            · simp [h, (uncovered_nil_iff U S).mpr h]
            · have h' : uncovered U S ≠ [] := fun hc => h ((uncovered_nil_iff U S).mp hc)
              simp [h, h']
    _ = subsetAltSum F (fun S =>
            subsetAltSum U (fun z =>
              if z.all (fun u => !S.any (fun A => A.contains u)) then 1 else 0)) := by
            apply subsetAltSum_congr
            intro S
            exact (subsetAltSum_guard_filter U (fun u => !S.any (fun A => A.contains u))).symm
    _ = subsetAltSum U (fun z =>
            subsetAltSum F (fun S =>
              if z.all (fun u => !S.any (fun A => A.contains u)) then 1 else 0)) :=
            subsetAltSum_swap F U _
    _ = subsetAltSum U (fun z =>
            subsetAltSum F (fun S =>
              if S.all (fun A => !z.any (fun u => A.contains u)) then 1 else 0)) := by
            apply subsetAltSum_congr
            intro z
            apply subsetAltSum_congr
            intro S
            rw [all_disjoint_comm]
    _ = subsetAltSum U (fun z => if missed F z = [] then 1 else 0) := by
            apply subsetAltSum_congr
            intro z
            exact subsetAltSum_guard_filter F (fun A => !z.any (fun u => A.contains u))
    _ = subsetAltSum U (fun z => if isHitting F z then 1 else 0) := by
            apply subsetAltSum_congr
            intro z
            by_cases h : isHitting F z = true
            · simp [h, (missed_nil_iff F z).mpr h]
            · have h' : missed F z ≠ [] := fun hc => h ((missed_nil_iff F z).mp hc)
              simp [h, h']

/-! ## 3. Exact Base Cube Sum (`EZ(λ^m, λ^n) = B m n`) -/

/-- Exact alternating sum over `n` boolean coordinates (`true` = nonempty block, weight `-1`;
    `false` = empty block, weight `+1`) with strictly fewer than `m` empty blocks. -/
def baseCubeSum : Nat → Nat → Int
  | 0, m => if 1 ≤ m then 1 else 0
  | n + 1, m =>
    if m = 0 then 0
    else baseCubeSum n (m - 1) - baseCubeSum n m

theorem baseCubeSum_zero_m (n : Nat) : baseCubeSum n 0 = 0 := by
  cases n <;> simp [baseCubeSum]

theorem baseCubeSum_gt (n m : Nat) (h : n < m) : baseCubeSum n m = if n = 0 then 1 else 0 := by
  induction n generalizing m with
  | zero =>
    have h1 : 1 ≤ m := by omega
    simp [baseCubeSum, h1]
  | succ n ih =>
    have hm0 : m ≠ 0 := by omega
    change (if m = 0 then (0 : Int) else baseCubeSum n (m - 1) - baseCubeSum n m) =
      if n + 1 = 0 then 1 else 0
    rw [ite_eq_right hm0]
    cases n with
    | zero =>
      have h1 : baseCubeSum 0 (m - 1) = 1 := by
        have hm1 : 1 ≤ m - 1 := by omega
        simp [baseCubeSum, hm1]
      have h2 : baseCubeSum 0 m = 1 := by
        have hm1 : 1 ≤ m := by omega
        simp [baseCubeSum, hm1]
      rw [h1, h2]
      decide
    | succ k =>
      have h1 : baseCubeSum (k + 1) (m - 1) = 0 := by
        simpa using ih (m - 1) (by omega)
      have h2 : baseCubeSum (k + 1) m = 0 := by
        simpa using ih m (by omega)
      rw [h1, h2]
      simp

/-- **Theorem 2 (Base Evaluation).**
    For all `1 ≤ m ≤ n`, `baseCubeSum n m = B m n = (-1)^{n-m+1} * binom (n-1) (m-1)`. -/
theorem baseCubeSum_eq_B (m n : Nat) (hm : 1 ≤ m) (hmn : m ≤ n) :
    baseCubeSum n m = B m n := by
  induction n generalizing m with
  | zero => omega
  | succ n ih =>
    have hm0 : m ≠ 0 := by omega
    change (if m = 0 then (0 : Int) else baseCubeSum n (m - 1) - baseCubeSum n m) = B m (n + 1)
    rw [ite_eq_right hm0]
    cases m with
    | zero => omega
    | succ k =>
      have hk1 : (k + 1) - 1 = k := by omega
      rw [hk1]
      cases k with
      | zero =>
        rw [baseCubeSum_zero_m, Int.zero_sub]
        cases n with
        | zero =>
          simp [baseCubeSum, B, binom_self, negOnePow_one]
        | succ n' =>
          rw [ih 1 (by omega) (by omega)]
          unfold B
          have h1 : 1 ≤ 1 ∧ 1 ≤ n' + 1 := ⟨by omega, by omega⟩
          have h2 : 1 ≤ 1 ∧ 1 ≤ n' + 2 := ⟨by omega, by omega⟩
          rw [ite_eq_left h1, ite_eq_left h2]
          simp only [Nat.sub_self, binom_zero_right]
          have : n' + 2 - 1 + 1 = (n' + 1 - 1 + 1) + 1 := by omega
          rw [this, negOnePow_succ (n' + 1 - 1 + 1), negOnePow_succ (n' + 1 - 1)]
          change -(-negOnePow (n' + 1 - 1) * 1) = -(-negOnePow (n' + 1 - 1)) * 1
          omega
      | succ j =>
        by_cases htop : j + 2 = n + 1
        · cases n with
          | zero => omega
          | succ n' =>
            have hj : j + 1 = n' + 1 := by omega
            have hleft : baseCubeSum (n' + 1) (j + 1) = -1 := by
              rw [ih (j + 1) (by omega) (by omega), hj]
              exact B_self (by omega)
            have hright : baseCubeSum (n' + 1) (j + 1 + 1) = 0 := by
              simpa using baseCubeSum_gt (n' + 1) (j + 1 + 1) (by omega)
            rw [hleft, hright]
            have hB : B (j + 1 + 1) (n' + 1 + 1) = -1 := by
              have : n' + 1 + 1 = j + 1 + 1 := by omega
              rw [this]
              exact B_self (by omega)
            rw [hB]
            omega
        · rw [ih (j + 1) (by omega) (by omega), ih (j + 1 + 1) (by omega) (by omega)]
          have hp := B_pascal (m := j + 1) (n := n) (by omega) (by omega)
          exact hp.symm

/-! ## 4. Left-Prepend Master Formula, Sharpness, and Hockey-Stick Identity -/

/-- Closed form `E e m n = ∑_{k=0}^{n-m} e^k * B m (n - k)` (recursive on `n`). -/
def E (e : Int) (m : Nat) : Nat → Int
  | 0 => 0
  | n + 1 =>
    if 1 ≤ m ∧ m ≤ n + 1 then
      e * E e m n + B m (n + 1)
    else 0

theorem E_succ_def (e : Int) (m n : Nat) :
    E e m (n + 1) =
      if 1 ≤ m ∧ m ≤ n + 1 then e * E e m n + B m (n + 1) else 0 := rfl

theorem E_eq_zero_of_lt (e : Int) {m n : Nat} (h : n < m) : E e m n = 0 := by
  cases n with
  | zero => rfl
  | succ k =>
    rw [E_succ_def]
    split <;> omega

theorem E_self (e : Int) {m : Nat} (hm : 1 ≤ m) : E e m m = -1 := by
  cases m with
  | zero => omega
  | succ k =>
    rw [E_succ_def]
    have h : 1 ≤ k + 1 ∧ k + 1 ≤ k + 1 := ⟨hm, Nat.le_refl _⟩
    rw [ite_eq_left h, E_eq_zero_of_lt e (by omega), Int.mul_zero, Int.zero_add]
    exact B_self hm

theorem E_recurrence (e : Int) {m n : Nat} (hm : 1 ≤ m) (hmn : m < n) :
    E e m n = e * E e m (n - 1) + B m n := by
  cases n with
  | zero => omega
  | succ k =>
    rw [E_succ_def]
    have h : 1 ≤ m ∧ m ≤ k + 1 := ⟨hm, by omega⟩
    rw [ite_eq_left h]
    simp only [Nat.add_sub_cancel]

/-- **Theorem 3 (Left-Prepend Vanishing / Smith's Conjecture).**
    For all `m, n : Nat`, `E 0 m n = B m n`. -/
theorem E_zero_eq_B (m n : Nat) : E 0 m n = B m n := by
  cases n with
  | zero =>
    unfold E B
    split <;> omega
  | succ k =>
    rw [E_succ_def]
    by_cases h : 1 ≤ m ∧ m ≤ k + 1
    · rw [ite_eq_left h, Int.zero_mul, Int.zero_add]
    · rw [ite_eq_right h]
      unfold B
      rw [ite_eq_right h]

/-- Exact value at `n = m + 1`: `E e m (m + 1) = m - e`. -/
theorem E_succ (e : Int) {m : Nat} (hm : 1 ≤ m) :
    E e m (m + 1) = (m : Int) - e := by
  rw [E_recurrence e hm (by omega)]
  simp only [Nat.add_sub_cancel]
  rw [E_self e hm, B_succ hm]
  omega

/-- **Theorem 4 (Sharpness Equivalence).**
    For all `e : Int` and `m ≥ 1`, `E e m (m + 1) = B m (m + 1) ↔ e = 0`. -/
theorem E_succ_eq_B_iff (e : Int) {m : Nat} (hm : 1 ≤ m) :
    E e m (m + 1) = B m (m + 1) ↔ e = 0 := by
  rw [E_succ e hm, B_succ hm]
  omega

/-- Global iff characterization: `(∀ n ≥ m, E e m n = B m n) ↔ e = 0`. -/
theorem E_eq_B_all_iff (e : Int) {m : Nat} (hm : 1 ≤ m) :
    (∀ n, m ≤ n → E e m n = B m n) ↔ e = 0 := by
  constructor
  · intro h
    exact (E_succ_eq_B_iff e hm).mp (h (m + 1) (by omega))
  · intro he n _
    rw [he, E_zero_eq_B]

/-- **Theorem 5 (Boundary Case `α = λ`, `|λ| ≥ 2`, `e = -1`).**
    By the hockey-stick identity, `E (-1) m n = B (m + 1) (n + 1)` for all `1 ≤ m ≤ n`. -/
theorem E_neg_one_eq_B_shift (m n : Nat) (hm : 1 ≤ m) (hmn : m ≤ n) :
    E (-1) m n = B (m + 1) (n + 1) := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hbase : m = k + 1
    · subst hbase
      rw [E_self (-1) hm, B_self (by omega)]
    · have hlt : m < k + 1 := by omega
      rw [E_recurrence (-1) hm hlt]
      simp only [Nat.add_sub_cancel]
      rw [ih (by omega)]
      have hp := B_pascal (m := m) (n := k + 1) hm hlt
      omega

/-! ## 5. Exact Block-State Sum Reduction for Left-Prepend -/

/-- Sum over `n` blocks for the `z_0 ≠ ∅` branch (with the `-1` factor from `z_0 ≠ ∅` included):
    - at `n = 0`: every block vacuously hits `L`, contributing `-1`;
    - at `n + 1`: block 1 misses `L` (weight `-e`, leaving `baseCubeSum n m`)
      or hits `L` (weight `+e`, recursing into `leftBlockTail e m n`). -/
def leftBlockTail (e : Int) (m : Nat) : Nat → Int
  | 0 => -1
  | n + 1 => e * (baseCubeSum n m + leftBlockTail e m n)

theorem leftBlockTail_cancel_of_lt (e : Int) (m n : Nat) (h : n < m) :
    baseCubeSum n m + leftBlockTail e m n = 0 := by
  induction n with
  | zero =>
    have hm1 : 1 ≤ m := by omega
    simp [baseCubeSum, leftBlockTail, hm1]
  | succ k ih =>
    change baseCubeSum (k + 1) m + e * (baseCubeSum k m + leftBlockTail e m k) = 0
    rw [ih (by omega), Int.mul_zero, Int.add_zero]
    simpa using baseCubeSum_gt (k + 1) m h

theorem leftBlockTail_eq_zero_at_self (e : Int) (m : Nat) (hm : 1 ≤ m) :
    leftBlockTail e m m = 0 := by
  cases m with
  | zero => omega
  | succ k =>
    change e * (baseCubeSum k (k + 1) + leftBlockTail e (k + 1) k) = 0
    rw [leftBlockTail_cancel_of_lt e (k + 1) k (by omega), Int.mul_zero]

/-- **Theorem 6 (Exact Block-State Reduction for Left-Prepend).**
    For all `e : Int` and all `1 ≤ m ≤ n`,
    `baseCubeSum n m + leftBlockTail e m n = E e m n`. -/
theorem leftBlock_sum_eq_E (e : Int) (m n : Nat) (hm : 1 ≤ m) (hmn : m ≤ n) :
    baseCubeSum n m + leftBlockTail e m n = E e m n := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hbase : m = k + 1
    · subst hbase
      rw [baseCubeSum_eq_B (k + 1) (k + 1) hm (Nat.le_refl _),
          leftBlockTail_eq_zero_at_self e (k + 1) hm,
          Int.add_zero, E_self e hm, B_self hm]
    · change baseCubeSum (k + 1) m + e * (baseCubeSum k m + leftBlockTail e m k) = E e m (k + 1)
      rw [ih (by omega), E_succ_def e m k, ite_eq_left ⟨hm, by omega⟩]
      rw [baseCubeSum_eq_B m (k + 1) hm (by omega)]
      omega

/-! ## 6. Two-Sided Sandwich Closed Form & Exact Properties -/

/-- Closed form `S eL eR m n = ∑_{k=0}^{n-m} eL^k * E eR m (n - k)`
    `= ∑_{k+r ≤ n-m} eL^k * eR^r * B m (n - k - r)`. -/
def S (eL eR : Int) (m : Nat) : Nat → Int
  | 0 => 0
  | n + 1 =>
    if 1 ≤ m ∧ m ≤ n + 1 then
      eL * S eL eR m n + E eR m (n + 1)
    else 0

theorem S_succ_def (eL eR : Int) (m n : Nat) :
    S eL eR m (n + 1) =
      if 1 ≤ m ∧ m ≤ n + 1 then eL * S eL eR m n + E eR m (n + 1) else 0 := rfl

theorem S_eq_zero_of_lt (eL eR : Int) {m n : Nat} (h : n < m) : S eL eR m n = 0 := by
  cases n with
  | zero => rfl
  | succ k =>
    rw [S_succ_def]
    split <;> omega

theorem S_self (eL eR : Int) {m : Nat} (hm : 1 ≤ m) : S eL eR m m = -1 := by
  cases m with
  | zero => omega
  | succ k =>
    rw [S_succ_def]
    have h : 1 ≤ k + 1 ∧ k + 1 ≤ k + 1 := ⟨hm, Nat.le_refl _⟩
    rw [ite_eq_left h, S_eq_zero_of_lt eL eR (by omega), Int.mul_zero, Int.zero_add]
    exact E_self eR hm

theorem S_recurrence_left (eL eR : Int) {m n : Nat} (hm : 1 ≤ m) (hmn : m < n) :
    S eL eR m n = eL * S eL eR m (n - 1) + E eR m n := by
  cases n with
  | zero => omega
  | succ k =>
    rw [S_succ_def]
    have h : 1 ≤ m ∧ m ≤ k + 1 := ⟨hm, by omega⟩
    rw [ite_eq_left h]
    simp only [Nat.add_sub_cancel]

theorem S_zero_left (eR : Int) (m n : Nat) : S 0 eR m n = E eR m n := by
  cases n with
  | zero => rfl
  | succ k =>
    rw [S_succ_def]
    by_cases h : 1 ≤ m ∧ m ≤ k + 1
    · rw [ite_eq_left h, Int.zero_mul, Int.zero_add]
    · rw [ite_eq_right h, E_succ_def, ite_eq_right h]

theorem S_zero_right (eL : Int) (m n : Nat) : S eL 0 m n = E eL m n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [S_succ_def, E_succ_def eL m k]
    by_cases h : 1 ≤ m ∧ m ≤ k + 1
    · rw [ite_eq_left h, ite_eq_left h, ih, E_zero_eq_B]
    · rw [ite_eq_right h, ite_eq_right h]

/-- **Theorem 7 (Two-Sided Sandwich Vanishing Corollary).**
    For all `m, n : Nat`, `S 0 0 m n = B m n`. -/
theorem S_zero_zero_eq_B (m n : Nat) : S 0 0 m n = B m n := by
  rw [S_zero_left, E_zero_eq_B]

theorem S_recurrence_right (eL eR : Int) (m n : Nat) :
    S eL eR m (n + 1) =
      if 1 ≤ m ∧ m ≤ n + 1 then eR * S eL eR m n + E eL m (n + 1) else 0 := by
  induction n with
  | zero =>
    rw [S_succ_def]
    by_cases h : 1 ≤ m ∧ m ≤ 1
    · rw [ite_eq_left h, ite_eq_left h]
      change eL * 0 + E eR m 1 = eR * 0 + E eL m 1
      have hm : m = 1 := by omega
      subst hm
      rw [E_self eR (by omega), E_self eL (by omega)]
      omega
    · rw [ite_eq_right h, ite_eq_right h]
  | succ k ih =>
    rw [S_succ_def]
    by_cases h : 1 ≤ m ∧ m ≤ k + 2
    · rw [ite_eq_left h, ite_eq_left h]
      by_cases h1 : 1 ≤ m ∧ m ≤ k + 1
      · have hS_rhs : S eL eR m (k + 1) = eL * S eL eR m k + E eR m (k + 1) := by
          rw [S_succ_def, ite_eq_left h1]
        have hS_lhs : S eL eR m (k + 1) = eR * S eL eR m k + E eL m (k + 1) := by
          rw [ih, ite_eq_left h1]
        rw [E_succ_def eR m (k + 1), ite_eq_left h,
            E_succ_def eL m (k + 1), ite_eq_left h]
        have hmul : eL * (eR * S eL eR m k) = eR * (eL * S eL eR m k) := by
          rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm eL eR]
        calc
          eL * S eL eR m (k + 1) + (eR * E eR m (k + 1) + B m (k + 2))
              = eL * (eR * S eL eR m k + E eL m (k + 1)) + (eR * E eR m (k + 1) + B m (k + 2)) := by
                  rw [hS_lhs]
          _ = eL * (eR * S eL eR m k) + eL * E eL m (k + 1) + (eR * E eR m (k + 1) + B m (k + 2)) := by
                  rw [Int.mul_add]
          _ = eR * (eL * S eL eR m k) + eR * E eR m (k + 1) + (eL * E eL m (k + 1) + B m (k + 2)) := by
                  rw [hmul]; omega
          _ = eR * (eL * S eL eR m k + E eR m (k + 1)) + (eL * E eL m (k + 1) + B m (k + 2)) := by
                  rw [Int.mul_add]
          _ = eR * S eL eR m (k + 1) + (eL * E eL m (k + 1) + B m (k + 2)) := by
                  rw [hS_rhs]
      · rw [ih, ite_eq_right h1]
        have hmeq : m = k + 2 := by omega
        subst hmeq
        rw [E_self eR (by omega), E_self eL (by omega)]
        omega
    · rw [ite_eq_right h, ite_eq_right h]

/-- Symmetry: `S eL eR m n = S eR eL m n` for all `eL, eR : Int` and `m, n : Nat`. -/
theorem S_comm (eL eR : Int) (m n : Nat) : S eL eR m n = S eR eL m n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [S_recurrence_right eL eR m k, S_succ_def eR eL m k, ih]

/-! ## 7. Exact Ordinary Generating Function Coefficient Identities -/

/-- Exact coefficient identity `(1 - e t) * ∑_{n≥m} E(e, m, n) t^n = ∑_{n≥m} B(m, n) t^n`. -/
theorem ogf_E_coeff (e : Int) (m n : Nat) :
    (if n = 0 then E e m 0 else E e m n - e * E e m (n - 1)) = B m n := by
  cases n with
  | zero =>
    unfold E B
    split <;> omega
  | succ k =>
    have hne : k + 1 ≠ 0 := by omega
    rw [ite_eq_right hne, Nat.add_sub_cancel, E_succ_def]
    by_cases h : 1 ≤ m ∧ m ≤ k + 1
    · rw [ite_eq_left h]
      omega
    · rw [ite_eq_right h]
      have hzero : E e m k = 0 := by
        cases m with
        | zero => cases k with | zero => rfl | succ j => rw [E_succ_def]; simp
        | succ m' => exact E_eq_zero_of_lt e (by omega)
      rw [hzero]
      unfold B
      rw [ite_eq_right h]
      omega

/-- Exact coefficient identity `(1 - eL t) * ∑_{n≥m} S(eL, eR, m, n) t^n = ∑_{n≥m} E(eR, m, n) t^n`. -/
theorem ogf_S_coeff (eL eR : Int) (m n : Nat) :
    (if n = 0 then S eL eR m 0 else S eL eR m n - eL * S eL eR m (n - 1)) = E eR m n := by
  cases n with
  | zero => rfl
  | succ k =>
    have hne : k + 1 ≠ 0 := by omega
    rw [ite_eq_right hne, Nat.add_sub_cancel, S_succ_def]
    by_cases h : 1 ≤ m ∧ m ≤ k + 1
    · rw [ite_eq_left h]
      omega
    · rw [ite_eq_right h]
      have hzero : S eL eR m k = 0 := by
        cases m with
        | zero => cases k with | zero => rfl | succ j => rw [S_succ_def]; simp
        | succ m' => exact S_eq_zero_of_lt eL eR (by omega)
      rw [hzero, E_succ_def, ite_eq_right h]
      omega

/-- Multiplication of a formal power series `f : Nat → Int` by `(1 + t)^m`. -/
def powOnePlusTMul (f : Nat → Int) : Nat → Nat → Int
  | 0, n => f n
  | m + 1, n =>
    if n = 0 then powOnePlusTMul f m 0
    else powOnePlusTMul f m n + powOnePlusTMul f m (n - 1)

theorem powOnePlusTMul_shift (d : Nat) (f g : Nat → Int)
    (hfg : ∀ r, f (r + 1) = g r) (hf0 : f 0 = 0) (r : Nat) :
    powOnePlusTMul f d r = if r = 0 then 0 else powOnePlusTMul g d (r - 1) := by
  induction d generalizing r with
  | zero =>
    cases r with
    | zero => simpa [powOnePlusTMul] using hf0
    | succ s => simpa [powOnePlusTMul] using hfg s
  | succ d ihd =>
    cases r with
    | zero =>
      simp only [powOnePlusTMul, ite_true]
      simpa using ihd 0
    | succ s =>
      have hne : s + 1 ≠ 0 := by omega
      simp only [powOnePlusTMul, ite_eq_right hne, Nat.add_sub_cancel]
      rw [ihd (s + 1), ihd s]
      simp only [ite_eq_right hne, Nat.add_sub_cancel]
      cases s with
      | zero =>
        simp only [ite_true, Int.add_zero]
      | succ t =>
        have hne' : t + 1 ≠ 0 := by omega
        simp only [ite_eq_right hne', Nat.add_sub_cancel]

theorem powOnePlusTMul_succ_right (f : Nat → Int) (d r : Nat) :
    powOnePlusTMul f (d + 1) r = powOnePlusTMul (powOnePlusTMul f 1) d r := by
  induction d generalizing r with
  | zero => rfl
  | succ d ihd =>
    cases r with
    | zero =>
      change powOnePlusTMul f (d + 1) 0 = powOnePlusTMul (powOnePlusTMul f 1) d 0
      exact ihd 0
    | succ s =>
      have hne : s + 1 ≠ 0 := by omega
      change powOnePlusTMul f (d + 1) (s + 1) + powOnePlusTMul f (d + 1) s =
        powOnePlusTMul (powOnePlusTMul f 1) d (s + 1) + powOnePlusTMul (powOnePlusTMul f 1) d s
      rw [ihd (s + 1), ihd s]

/-- **Theorem 8 (Exact OGF Coefficient Identity).**
    For all `m ≥ 1` and all `n : Nat`, the coefficient of `t^n` in
    `(1 + t)^m * ∑_{k ≥ m} B(m, k) t^k` equals `-1` if `n = m` and `0` otherwise. -/
theorem ogf_B_coeff (m n : Nat) (hm : 1 ≤ m) :
    powOnePlusTMul (B m) m n = if n = m then -1 else 0 := by
  induction m generalizing n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      cases n with
      | zero => simp [powOnePlusTMul, B]
      | succ j =>
        have hne : j + 1 ≠ 0 := by omega
        simp only [powOnePlusTMul, ite_eq_right hne, Nat.add_sub_cancel]
        cases j with
        | zero => simp [B, binom_self, negOnePow_one]
        | succ i =>
          have h1 : B 1 (i + 2) = negOnePow (i + 2) := by
            unfold B
            rw [ite_eq_left ⟨by omega, by omega⟩]
            simp only [Nat.sub_self, binom_zero_right]
            have : i + 2 - 1 + 1 = i + 2 := by omega
            rw [this]
            change negOnePow (i + 2) * 1 = negOnePow (i + 2)
            exact Int.mul_one _
          have h2 : B 1 (i + 1) = negOnePow (i + 1) := by
            unfold B
            rw [ite_eq_left ⟨by omega, by omega⟩]
            simp only [Nat.sub_self, binom_zero_right]
            have : i + 1 - 1 + 1 = i + 1 := by omega
            rw [this]
            change negOnePow (i + 1) * 1 = negOnePow (i + 1)
            exact Int.mul_one _
          rw [h1, h2, negOnePow_succ]
          have hne1 : i + 1 + 1 ≠ 1 := by omega
          rw [ite_eq_right hne1]
          omega
    | succ j =>
      have hshift : ∀ r, powOnePlusTMul (B (j + 2)) 1 (r + 1) = B (j + 1) r := by
        intro r
        have hne : r + 1 ≠ 0 := by omega
        simp only [powOnePlusTMul, ite_eq_right hne, Nat.add_sub_cancel]
        by_cases hlt : r < j + 1
        · rw [B_eq_zero_of_lt (by omega), B_eq_zero_of_lt (by omega), B_eq_zero_of_lt hlt]
          omega
        · by_cases heq : r = j + 1
          · subst heq
            rw [B_self (by omega), B_eq_zero_of_lt (by omega), B_self (by omega)]
            omega
          · have hp : B (j + 2) (r + 1) = B (j + 1) r - B (j + 2) r :=
              B_pascal (m := j + 1) (n := r) (by omega) (by omega)
            rw [hp]
            omega
      have hzero : powOnePlusTMul (B (j + 2)) 1 0 = 0 := by
        simp [powOnePlusTMul, B]
      rw [powOnePlusTMul_succ_right (B (j + 2)) (j + 1) n]
      rw [powOnePlusTMul_shift (j + 1) (powOnePlusTMul (B (j + 2)) 1) (B (j + 1)) hshift hzero n]
      cases n with
      | zero => simp
      | succ s =>
        have hne : s + 1 ≠ 0 := by omega
        rw [ite_eq_right hne, Nat.add_sub_cancel, ih s (by omega)]
        by_cases hs : s = j + 1 <;> simp [hs] <;> omega

end SmithEZ
