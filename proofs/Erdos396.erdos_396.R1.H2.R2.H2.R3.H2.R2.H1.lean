import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R2

/- The original proof by @intellicoins1 (#54019) counted a prefix of carry positions directly.
The shortening by @Titan-MP applies Catalan integrality and Kummer's theorem. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R2.H1 := by
  intro p n L hp _ h
  have divisibility := (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero n)).mp
    (h.trans (Nat.succ_dvd_centralBinom n))
  simpa only [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp (Nat.lt_succ_self (Nat.log p (n + n))),
    Nat.succ_eq_add_one, Finset.Ico_add_one_right_eq_Icc] using divisibility

