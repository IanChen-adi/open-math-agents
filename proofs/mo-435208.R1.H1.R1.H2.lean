import OMAReductions.R_mo_435208_R1_H1_R1

/-! Step H2: a nonsquare `n` has a prime of odd multiplicity. Write `n = b ^ 2 * a` with `a`
squarefree; `a ≠ 1` since `n` is not a square, so some prime `p` divides `a` exactly once and
`n.factorization p = 2 * b.factorization p + 1`. -/

theorem OMA.solution : OMA.R_mo_435208_R1_H1_R1.H2 := by
  intro n hn
  obtain ⟨a, b, hab, ha⟩ := Nat.sq_mul_squarefree n
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hn ⟨0, rfl⟩
  have ha1 : a ≠ 1 := by
    rintro rfl
    exact hn ⟨b, by rw [← hab]; ring⟩
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hn0 (by rw [← hab]; ring)
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact hn0 (by rw [← hab]; ring)
  obtain ⟨p, hp, hpa⟩ := Nat.exists_prime_and_dvd ha1
  refine ⟨p, hp, ?_⟩
  have h1 : a.factorization p = 1 := by
    have hle := (Nat.squarefree_iff_factorization_le_one ha0).1 ha p
    have hpos : 0 < a.factorization p := hp.factorization_pos_of_dvd ha0 hpa
    omega
  rw [← hab, Nat.factorization_mul (pow_ne_zero 2 hb0) ha0, Finsupp.add_apply,
    Nat.factorization_pow, h1]
  exact ⟨b.factorization p, by simp [two_mul]⟩
