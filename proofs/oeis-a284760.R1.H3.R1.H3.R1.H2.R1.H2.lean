import OMAReductions.R_oeis_a284760_R1_H3_R1_H3_R1_H2_R1

/-!
Step oeis-a284760.R1.H3.R1.H3.R1.H2.R1.H2: for odd n > 1 such that no prime factor p has
p - 1 ∣ n - 3 or p - 1 ∣ n - 5, n⁴ ∣ S(n) forces n² ∣ num(B_{n-3}).

D is the product of the primes q < n with q ∤ n. By von Staudt-Clausen (`bern_int_gen`),
n D B_k is an integer for k ≤ n - 2, and D B_{n-3}, D B_{n-5} are integers. Faulhaber
(`sum_range_pow`) times n D gives
  (n-1) n D S(n) = n⁵ Z + n⁵ c₄ C(n-1,4) + n³ c₂ C(n-1,2),   c₂ = D B_{n-3}, c₄ = D B_{n-5}.
If n⁴ ∣ S(n) then n² ∣ c₂ C(n-1,2), so n² ∣ c₂ (gcd(n, C(n-1,2)) = 1) and n² ∣ num(B_{n-3})
(gcd(n, D) = 1).
-/

open Finset

namespace OMA.A284760C

theorem bern_int_gen (E k : ℕ) (hE : ∀ q : ℕ, q.Prime → q < k + 2 → (q - 1) ∣ k → q ∣ E) :
    ∃ c : ℤ, (E : ℚ) * bernoulli k = c := by
  rcases Nat.even_or_odd k with ⟨j, hj⟩ | hodd
  · rcases Nat.eq_zero_or_pos j with rfl | hj0
    · have hk0 : k = 0 := by omega
      subst hk0
      exact ⟨E, by simp⟩
    · obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen j
      have hk2 : k = 2 * j := by omega
      subst hk2
      refine ⟨(E : ℤ) * z -
        ∑ q ∈ range (2 * j + 2) with q.Prime ∧ (q - 1) ∣ 2 * j, ((E / q : ℕ) : ℤ), ?_⟩
      have hB : bernoulli (2 * j) =
          (z : ℚ) - ∑ q ∈ range (2 * j + 2) with q.Prime ∧ (q - 1) ∣ 2 * j, (1 : ℚ) / q := by
        rw [hz]; ring
      rw [hB, mul_sub, Finset.mul_sum]
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_sum, Int.cast_natCast]
      congr 1
      refine Finset.sum_congr rfl fun q hq => ?_
      have hq' := Finset.mem_filter.1 hq
      have hqlt : q < 2 * j + 2 := Finset.mem_range.1 hq'.1
      have hq0 : 0 < q := hq'.2.1.pos
      have hdvd : q ∣ E := hE q hq'.2.1 hqlt hq'.2.2
      rw [Nat.cast_div hdvd (by exact_mod_cast hq0.ne')]
      ring
  · rcases (show k = 1 ∨ 1 < k by obtain ⟨t, rfl⟩ := hodd; omega) with rfl | hk1
    · have h2 : 2 ∣ E := hE 2 Nat.prime_two (by norm_num) (by norm_num)
      obtain ⟨d, hd⟩ := h2
      refine ⟨-(d : ℤ), ?_⟩
      rw [bernoulli_one, hd]
      push_cast
      ring
    · exact ⟨0, by rw [bernoulli_eq_zero_of_odd hodd hk1]; simp⟩

theorem mainH2 (n : ℕ) (hn : 1 < n) (hodd : Odd n)
    (h3 : ∀ p : ℕ, p.Prime → p ∣ n → ¬ (p - 1) ∣ (n - 3))
    (h5 : ∀ p : ℕ, p.Prime → p ∣ n → ¬ (p - 1) ∣ (n - 5))
    (hB : ¬ (n : ℤ) ^ 2 ∣ (bernoulli (n - 3)).num) :
    (∑ i ∈ Finset.Ico 1 n, i ^ (n - 2)) % n ^ 4 ≠ 0 := by
  obtain ⟨t, ht⟩ := hodd
  have hn7 : 7 ≤ n := by
    rcases (show n = 3 ∨ n = 5 ∨ 7 ≤ n by omega) with h | h | h
    · subst h; exact absurd (by decide : (3 - 1) ∣ (3 - 3)) (h3 3 Nat.prime_three dvd_rfl)
    · subst h; exact absurd (by decide : (5 - 1) ∣ (5 - 5)) (h5 5 Nat.prime_five dvd_rfl)
    · exact h
  obtain ⟨r, hr⟩ : ∃ r, n = r + 7 := ⟨n - 7, by omega⟩
  obtain ⟨u, hu⟩ : ∃ u, r = 2 * u := ⟨t - 3, by omega⟩
  have e2 : n - 2 = r + 5 := by omega
  have e3 : n - 3 = r + 4 := by omega
  have e5 : n - 5 = r + 2 := by omega
  rw [e2]
  rw [e3] at hB
  set D : ℕ := ∏ q ∈ (range n).filter (fun q => q.Prime ∧ ¬ q ∣ n), q with hD
  have hDq : ∀ q, q.Prime → q < n → ¬ q ∣ n → q ∣ D := fun q hq hqn hnd =>
    Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 hqn, hq, hnd⟩)
  have hcopD : Nat.Coprime n D := Nat.Coprime.prod_right fun q hq =>
    ((Nat.Prime.coprime_iff_not_dvd (Finset.mem_filter.1 hq).2.1).2
      (Finset.mem_filter.1 hq).2.2).symm
  have hnD : ∀ j, j + 2 ≤ n → ∃ c : ℤ, ((n * D : ℕ) : ℚ) * bernoulli j = c := fun j hj =>
    bern_int_gen (n * D) j fun q hq hqj _ => by
      by_cases hqn : q ∣ n
      · exact Dvd.dvd.mul_right hqn _
      · exact Dvd.dvd.mul_left (hDq q hq (by omega) hqn) _
  obtain ⟨c₂, hc₂⟩ := bern_int_gen D (r + 4) fun q hq hqj hdiv => by
    by_cases hqn : q ∣ n
    · exact absurd (by rw [e3]; exact hdiv) (h3 q hq hqn)
    · exact hDq q hq (by omega) hqn
  obtain ⟨c₄, hc₄⟩ := bern_int_gen D (r + 2) fun q hq hqj hdiv => by
    by_cases hqn : q ∣ n
    · exact absurd (by rw [e5]; exact hdiv) (h5 q hq hqn)
    · exact hDq q hq (by omega) hqn
  set S : ℕ := ∑ i ∈ Finset.Ico 1 n, i ^ (r + 5) with hS_def
  have hS : (S : ℚ) = ∑ i ∈ range n, (i : ℚ) ^ (r + 5) := by
    rw [hS_def, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (show 0 < n by omega)]
    push_cast
    simp
  have hF := sum_range_pow n (r + 5)
  rw [show r + 5 + 1 = r + 6 from rfl] at hF
  set F : ℕ → ℚ := fun j => ((n * D : ℕ) : ℚ) * bernoulli j * ((r + 6).choose j : ℚ) *
    (n : ℚ) ^ (r + 6 - j) with hF_def
  have hQ : ((r + 6 : ℕ) : ℚ) * ((n * D : ℕ) : ℚ) * (S : ℚ) = ∑ j ∈ range (r + 6), F j := by
    rw [hS, hF, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h4 : ((r + 5 : ℕ) : ℚ) + 1 ≠ 0 := by positivity
    simp only [hF_def]
    field_simp
    push_cast
    ring
  have hsplit : ∑ j ∈ range (r + 6), F j =
      ∑ j ∈ range (r + 2), F j + F (r + 2) + F (r + 3) + F (r + 4) + F (r + 5) := by
    simp only [Finset.sum_range_succ]
  have hF3 : F (r + 3) = 0 := by
    simp only [hF_def]
    rw [bernoulli_eq_zero_of_odd ⟨u + 1, by omega⟩ (by omega)]
    ring
  have hF5 : F (r + 5) = 0 := by
    simp only [hF_def]
    rw [bernoulli_eq_zero_of_odd ⟨u + 2, by omega⟩ (by omega)]
    ring
  have hlow : ∃ z : ℤ, ∑ j ∈ range (r + 2), F j = (n : ℚ) ^ 5 * z := by
    refine Finset.sum_induction F (fun x => ∃ z : ℤ, x = (n : ℚ) ^ 5 * z) ?_ ?_ ?_
    · rintro a b ⟨za, rfl⟩ ⟨zb, rfl⟩
      exact ⟨za + zb, by push_cast; ring⟩
    · exact ⟨0, by simp⟩
    · intro j hj
      have hj' : j < r + 2 := Finset.mem_range.1 hj
      obtain ⟨c, hc⟩ := hnD j (by omega)
      refine ⟨c * ((r + 6).choose j : ℤ) * (n : ℤ) ^ (r + 1 - j), ?_⟩
      simp only [hF_def]
      rw [hc, show r + 6 - j = 5 + (r + 1 - j) by omega, pow_add]
      push_cast
      ring
  obtain ⟨Z, hZ⟩ := hlow
  have hm4 : F (r + 2) = (n : ℚ) ^ 5 * (c₄ * ((r + 6).choose (r + 2) : ℚ)) := by
    simp only [hF_def]
    rw [Nat.cast_mul, mul_assoc (n : ℚ) (D : ℚ), hc₄, show r + 6 - (r + 2) = 4 by omega]
    ring
  have hm2 : F (r + 4) = (n : ℚ) ^ 3 * (c₂ * ((r + 6).choose (r + 4) : ℚ)) := by
    simp only [hF_def]
    rw [Nat.cast_mul, mul_assoc (n : ℚ) (D : ℚ), hc₂, show r + 6 - (r + 4) = 2 by omega]
    ring
  have hZeq : ((r + 6 : ℕ) : ℤ) * ((n * D : ℕ) : ℤ) * (S : ℤ) =
      (n : ℤ) ^ 5 * Z + (n : ℤ) ^ 5 * (c₄ * ((r + 6).choose (r + 2) : ℤ)) +
      (n : ℤ) ^ 3 * (c₂ * ((r + 6).choose (r + 4) : ℤ)) := by
    have := hQ
    rw [hsplit, hF3, hF5, hZ, hm4, hm2] at this
    exact_mod_cast (by rw [this]; ring : ((r + 6 : ℕ) : ℚ) * ((n * D : ℕ) : ℚ) * (S : ℚ) =
      (n : ℚ) ^ 5 * Z + (n : ℚ) ^ 5 * (c₄ * ((r + 6).choose (r + 2) : ℚ)) +
      (n : ℚ) ^ 3 * (c₂ * ((r + 6).choose (r + 4) : ℚ)))
  have hsymm : (r + 6).choose (r + 4) = (r + 6).choose 2 := by
    rw [show r + 4 = r + 6 - 2 by omega, Nat.choose_symm (by omega)]
  have hC2 : (r + 6).choose (r + 4) * 2 = (r + 6) * (r + 5) := by
    rw [hsymm, Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self (r + 6)).two_dvd]
    rfl
  have hcopC : Nat.Coprime n ((r + 6).choose (r + 4)) := by
    apply Nat.coprime_of_dvd
    intro q hq hqn hqC
    have h2 : q ∣ (r + 6) * (r + 5) := by rw [← hC2]; exact Dvd.dvd.mul_right hqC 2
    rcases (Nat.Prime.dvd_mul hq).1 h2 with h | h
    · have h1 : q ∣ 1 := by
        have := Nat.dvd_sub hqn h
        rwa [show n - (r + 6) = 1 by omega] at this
      exact hq.one_lt.ne' (Nat.dvd_one.1 h1)
    · have h1 : q ∣ 2 := by
        have := Nat.dvd_sub hqn h
        rwa [show n - (r + 5) = 2 by omega] at this
      have hq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 h1
      subst hq2
      omega
  intro hmod
  have hS4 : (n : ℤ) ^ 4 ∣ (S : ℤ) := by exact_mod_cast Nat.dvd_of_mod_eq_zero hmod
  have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have h1 : (n : ℤ) ^ 3 * (n : ℤ) ^ 2 ∣ (n : ℤ) ^ 3 * (c₂ * ((r + 6).choose (r + 4) : ℤ)) := by
    have e : (n : ℤ) ^ 3 * (c₂ * ((r + 6).choose (r + 4) : ℤ)) =
        ((r + 6 : ℕ) : ℤ) * ((n * D : ℕ) : ℤ) * (S : ℤ) - (n : ℤ) ^ 5 * Z -
        (n : ℤ) ^ 5 * (c₄ * ((r + 6).choose (r + 2) : ℤ)) := by rw [hZeq]; ring
    rw [e, show (n : ℤ) ^ 3 * (n : ℤ) ^ 2 = (n : ℤ) ^ 5 by ring]
    refine dvd_sub (dvd_sub ?_ (dvd_mul_right _ _)) (dvd_mul_right _ _)
    have e' : ((r + 6 : ℕ) : ℤ) * ((n * D : ℕ) : ℤ) * (S : ℤ) =
        (n : ℤ) * ((((r + 6 : ℕ) : ℤ) * (D : ℤ)) * (S : ℤ)) := by
      push_cast; ring
    rw [e', show (n : ℤ) ^ 5 = n * n ^ 4 by ring]
    exact mul_dvd_mul_left _ (Dvd.dvd.mul_left hS4 _)
  have h2 : (n : ℤ) ^ 2 ∣ c₂ * ((r + 6).choose (r + 4) : ℤ) :=
    (mul_dvd_mul_iff_left (pow_ne_zero 3 hn0)).1 h1
  have hcopC' : IsCoprime ((n : ℤ) ^ 2) ((r + 6).choose (r + 4) : ℤ) :=
    (Nat.isCoprime_iff_coprime.2 hcopC).pow_left
  have h3' : (n : ℤ) ^ 2 ∣ c₂ := hcopC'.dvd_of_dvd_mul_right h2
  have hnum : (D : ℤ) * (bernoulli (r + 4)).num = c₂ * ((bernoulli (r + 4)).den : ℤ) := by
    have hq : (D : ℚ) * ((bernoulli (r + 4)).num : ℚ) =
        (c₂ : ℚ) * ((bernoulli (r + 4)).den : ℚ) := by
      rw [← hc₂, mul_assoc, Rat.mul_den_eq_num]
    exact_mod_cast hq
  have hcopD' : IsCoprime ((n : ℤ) ^ 2) (D : ℤ) := (Nat.isCoprime_iff_coprime.2 hcopD).pow_left
  apply hB
  have h4 : (n : ℤ) ^ 2 ∣ (D : ℤ) * (bernoulli (r + 4)).num := by
    rw [hnum]; exact Dvd.dvd.mul_right h3' _
  exact hcopD'.dvd_of_dvd_mul_left h4

end OMA.A284760C

theorem OMA.solution : OMA.R_oeis_a284760_R1_H3_R1_H3_R1_H2_R1.H2 := by
  unfold OMA.R_oeis_a284760_R1_H3_R1_H3_R1_H2_R1.H2
  intro n hn hodd h3 h5 hB
  exact OMA.A284760C.mainH2 n hn hodd h3 h5 hB
