import OMAReductions.R_Erdos50_erdos_50_R2_H1_R2

-- Step Erdos50.erdos_50.R2.H1.R2.H2: hypothesis H2 of reduction Erdos50.erdos_50.R2.H1.R2
-- Credit: @adanthar
-- H2 := ∀ d : ℕ, 0 < d →   ∃ r : ℕ, Squarefree r ∧ 0 < r ∧ r ≤ d ∧ (Nat.totient r : ℝ) / r = (Nat.totient d : ℝ) / d
-- Proof: take r = rad d = ∏_{p ∣ d} p; φ(n)/n = ∏_{p ∣ n} (1 - 1/p) depends only on the prime factors.

theorem OMA.solution : OMA.R_Erdos50_erdos_50_R2_H1_R2.H2 := by
  intro d hd
  refine ⟨∏ p ∈ d.primeFactors, p, ?_, ?_, ?_, ?_⟩
  · refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_)
      fun p hp => (Nat.prime_of_mem_primeFactors hp).prime.squarefree
    simp only [← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq
  · exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  · exact Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd d)
  · have key : ∀ n : ℕ, n ≠ 0 →
        (Nat.totient n : ℝ) / n = ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
      intro n hn
      have h := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors n)
      push_cast at h
      rw [h, mul_div_cancel_left₀ _ (by exact_mod_cast hn)]
    have hr : (∏ p ∈ d.primeFactors, p) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero
    rw [key _ hr, key _ hd.ne', Nat.primeFactors_prod_primeFactors]
