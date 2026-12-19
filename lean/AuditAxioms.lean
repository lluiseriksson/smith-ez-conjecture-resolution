import SmithEZ

def main : IO Unit := do
  IO.println s!"SmithEZ Lean 4.36.0 pure-Init audit target OK"
  IO.println s!"B(1,3)={SmithEZ.B 1 3} E(2,1,2)={SmithEZ.E 2 1 2} S(1,1,1,3)={SmithEZ.S 1 1 1 3}"

#print axioms SmithEZ.no_boundary_adjacency_iff
#print axioms SmithEZ.B_self
#print axioms SmithEZ.B_succ
#print axioms SmithEZ.B_pascal
#print axioms SmithEZ.hitting_set_duality
#print axioms SmithEZ.baseCubeSum_eq_B
#print axioms SmithEZ.E_zero_eq_B
#print axioms SmithEZ.E_succ_eq_B_iff
#print axioms SmithEZ.E_eq_B_all_iff
#print axioms SmithEZ.E_neg_one_eq_B_shift
#print axioms SmithEZ.leftBlock_sum_eq_E
#print axioms SmithEZ.S_zero_left
#print axioms SmithEZ.S_zero_right
#print axioms SmithEZ.S_zero_zero_eq_B
#print axioms SmithEZ.S_comm
#print axioms SmithEZ.ogf_E_coeff
#print axioms SmithEZ.ogf_S_coeff
#print axioms SmithEZ.ogf_B_coeff
