import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R1

-- Step Erdos396.erdos_396.R1.H2.R3.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R3.H2.R1.H2.R1
-- Credit: @Lexovian
-- Shorter proof: @Titan-MP

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R1.H1 := by
  intro n p _ _
  apply Finset.card_le_card
  apply Finset.monotone_filter_right
  intro j hj hd
  cases j with
  | zero => simp_all
  | succ k =>
    simp only [Nat.add_one_sub_one] at hd
    rw [pow_succ, Nat.mod_mul]
    nlinarith [Nat.mul_le_mul_left (p^k) hd, Nat.zero_le (n % p^k)]
