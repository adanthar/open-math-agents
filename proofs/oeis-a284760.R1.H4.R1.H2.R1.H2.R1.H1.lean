import OMAReductions.R_oeis_a284760_R1_H4_R1_H2_R1_H2_R1

/-!
Step oeis-a284760.R1.H4.R1.H2.R1.H2.R1.H1: for primes p ≥ 7, p² ∣ num(B_{p-3}) implies
p³ ∣ ∑_{i<p} i^(p-3).

`lemL`: for 4 ≤ m even with p - 1 ∤ m, p - 1 ∤ m - 2, p ∤ m + 1, Faulhaber times p D
(D = product of the primes q < m + 2, q ≠ p) gives
  (m+1) p D ∑_{i<p} i^m = p⁴ Z + p⁴ D B_{m-2} C(m+1,3) + p² (m+1) D B_m,
with all of Z, D B_{m-2}, D B_m integers (von Staudt-Clausen). If p² ∣ num(B_m) then p² ∣ D B_m,
so p⁴ divides the right side, and p³ ∣ ∑_{i<p} i^m since p ∤ (m+1) D.
-/

open Finset

namespace OMA.A284760L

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


theorem lemL (p m : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hm4 : 4 ≤ m) (hme : Even m)
    (h1 : ¬ (p - 1) ∣ m) (h2 : ¬ (p - 1) ∣ (m - 2)) (h3 : ¬ p ∣ (m + 1))
    (hB : (p : ℤ) ^ 2 ∣ (bernoulli m).num) :
    p ^ 3 ∣ ∑ i ∈ Finset.Ico 1 p, i ^ m := by
  obtain ⟨t, ht⟩ := hme
  obtain ⟨r, hr⟩ : ∃ r, m = r + 4 := ⟨m - 4, by omega⟩
  obtain ⟨u, hu⟩ : ∃ u, r = 2 * u := ⟨t - 2, by omega⟩
  subst hr
  rw [show r + 4 - 2 = r + 2 by omega] at h2
  set D : ℕ := ∏ q ∈ (range (r + 6)).filter (fun q => q.Prime ∧ q ≠ p), q with hD
  have hDq : ∀ q, q.Prime → q < r + 6 → q ≠ p → q ∣ D := fun q hq hqn hne =>
    Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 hqn, hq, hne⟩)
  have hcopD : Nat.Coprime p D := Nat.Coprime.prod_right fun q hq =>
    (Nat.coprime_primes hp (Finset.mem_filter.1 hq).2.1).2 (Finset.mem_filter.1 hq).2.2.symm
  have hG : ∀ j, j ≤ r + 4 → ∃ c : ℤ, ((p * D : ℕ) : ℚ) * bernoulli j = c := fun j hj =>
    bern_int_gen (p * D) j fun q hq hqj _ => by
      by_cases hqp : q = p
      · subst hqp; exact Dvd.dvd.mul_right dvd_rfl _
      · exact Dvd.dvd.mul_left (hDq q hq (by omega) hqp) _
  obtain ⟨cm, hcm⟩ := bern_int_gen D (r + 4) fun q hq hqj hdiv => by
    by_cases hqp : q = p
    · subst hqp; exact absurd hdiv h1
    · exact hDq q hq (by omega) hqp
  obtain ⟨c', hc'⟩ := bern_int_gen D (r + 2) fun q hq hqj hdiv => by
    by_cases hqp : q = p
    · subst hqp; exact absurd hdiv h2
    · exact hDq q hq (by omega) hqp
  set A : ℕ := ∑ i ∈ Finset.Ico 1 p, i ^ (r + 4) with hA_def
  have hA : (A : ℚ) = ∑ i ∈ range p, (i : ℚ) ^ (r + 4) := by
    rw [hA_def, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (show 0 < p by omega)]
    push_cast
    simp
  have hF := sum_range_pow p (r + 4)
  rw [show r + 4 + 1 = r + 5 from rfl] at hF
  set F : ℕ → ℚ := fun j => ((p * D : ℕ) : ℚ) * bernoulli j * ((r + 5).choose j : ℚ) *
    (p : ℚ) ^ (r + 5 - j) with hF_def
  have hQ : ((r + 5 : ℕ) : ℚ) * ((p * D : ℕ) : ℚ) * (A : ℚ) = ∑ j ∈ range (r + 5), F j := by
    rw [hA, hF, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h4 : ((r + 4 : ℕ) : ℚ) + 1 ≠ 0 := by positivity
    simp only [hF_def]
    field_simp
    push_cast
    ring
  have hsplit : ∑ j ∈ range (r + 5), F j =
      ∑ j ∈ range (r + 2), F j + F (r + 2) + F (r + 3) + F (r + 4) := by
    simp only [Finset.sum_range_succ]
  have hF3 : F (r + 3) = 0 := by
    simp only [hF_def]
    rw [bernoulli_eq_zero_of_odd ⟨u + 1, by omega⟩ (by omega)]
    ring
  have hlow : ∃ z : ℤ, ∑ j ∈ range (r + 2), F j = (p : ℚ) ^ 4 * z := by
    refine Finset.sum_induction F (fun x => ∃ z : ℤ, x = (p : ℚ) ^ 4 * z) ?_ ?_ ?_
    · rintro a b ⟨za, rfl⟩ ⟨zb, rfl⟩
      exact ⟨za + zb, by push_cast; ring⟩
    · exact ⟨0, by simp⟩
    · intro j hj
      have hj' : j < r + 2 := Finset.mem_range.1 hj
      obtain ⟨c, hc⟩ := hG j (by omega)
      refine ⟨c * ((r + 5).choose j : ℤ) * (p : ℤ) ^ (r + 1 - j), ?_⟩
      simp only [hF_def]
      rw [hc, show r + 5 - j = 4 + (r + 1 - j) by omega, pow_add]
      push_cast
      ring
  obtain ⟨Z, hZ⟩ := hlow
  have hm2 : F (r + 2) = (p : ℚ) ^ 4 * (c' * ((r + 5).choose (r + 2) : ℚ)) := by
    simp only [hF_def]
    rw [Nat.cast_mul, mul_assoc (p : ℚ) (D : ℚ), hc', show r + 5 - (r + 2) = 3 by omega]
    ring
  have hm0 : F (r + 4) = (p : ℚ) ^ 2 * (cm * ((r + 5).choose (r + 4) : ℚ)) := by
    simp only [hF_def]
    rw [Nat.cast_mul, mul_assoc (p : ℚ) (D : ℚ), hcm, show r + 5 - (r + 4) = 1 by omega]
    ring
  have hZeq : ((r + 5 : ℕ) : ℤ) * ((p * D : ℕ) : ℤ) * (A : ℤ) =
      (p : ℤ) ^ 4 * Z + (p : ℤ) ^ 4 * (c' * ((r + 5).choose (r + 2) : ℤ)) +
      (p : ℤ) ^ 2 * (cm * ((r + 5).choose (r + 4) : ℤ)) := by
    have := hQ
    rw [hsplit, hF3, hZ, hm2, hm0] at this
    exact_mod_cast (by rw [this]; ring : ((r + 5 : ℕ) : ℚ) * ((p * D : ℕ) : ℚ) * (A : ℚ) =
      (p : ℚ) ^ 4 * Z + (p : ℚ) ^ 4 * (c' * ((r + 5).choose (r + 2) : ℚ)) +
      (p : ℚ) ^ 2 * (cm * ((r + 5).choose (r + 4) : ℚ)))
  -- p² ∣ cm
  have hnum : (D : ℤ) * (bernoulli (r + 4)).num = cm * ((bernoulli (r + 4)).den : ℤ) := by
    have hq : (D : ℚ) * ((bernoulli (r + 4)).num : ℚ) =
        (cm : ℚ) * ((bernoulli (r + 4)).den : ℚ) := by
      rw [← hcm, mul_assoc, Rat.mul_den_eq_num]
    exact_mod_cast hq
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have hcopden : IsCoprime ((bernoulli (r + 4)).den : ℤ) (bernoulli (r + 4)).num := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
    exact (bernoulli (r + 4)).reduced
  have hdenD : ((bernoulli (r + 4)).den : ℤ) ∣ (D : ℤ) :=
    hcopden.dvd_of_dvd_mul_right ⟨cm, by rw [hnum]; ring⟩
  have hpden : IsCoprime ((p : ℤ) ^ 2) ((bernoulli (r + 4)).den : ℤ) := by
    apply IsCoprime.pow_left
    rw [hpZ.coprime_iff_not_dvd]
    intro h
    have : (p : ℤ) ∣ (D : ℤ) := h.trans hdenD
    exact (Nat.Prime.coprime_iff_not_dvd hp).1 hcopD (by exact_mod_cast this)
  have hcm2 : (p : ℤ) ^ 2 ∣ cm := by
    have : (p : ℤ) ^ 2 ∣ cm * ((bernoulli (r + 4)).den : ℤ) := by
      rw [← hnum]; exact Dvd.dvd.mul_left hB _
    exact hpden.dvd_of_dvd_mul_right this
  -- conclude
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h4 : (p : ℤ) * (p : ℤ) ^ 3 ∣ (p : ℤ) * (((r + 5 : ℕ) : ℤ) * (D : ℤ) * (A : ℤ)) := by
    have e : (p : ℤ) * (((r + 5 : ℕ) : ℤ) * (D : ℤ) * (A : ℤ)) =
        ((r + 5 : ℕ) : ℤ) * ((p * D : ℕ) : ℤ) * (A : ℤ) := by push_cast; ring
    rw [e, hZeq, show (p : ℤ) * (p : ℤ) ^ 3 = (p : ℤ) ^ 4 by ring]
    obtain ⟨w, hw⟩ := hcm2
    refine dvd_add (dvd_add (dvd_mul_right _ _) (dvd_mul_right _ _)) ⟨w * ((r + 5).choose (r + 4) : ℤ), ?_⟩
    rw [hw]; ring
  have h5 : (p : ℤ) ^ 3 ∣ ((r + 5 : ℕ) : ℤ) * (D : ℤ) * (A : ℤ) :=
    (mul_dvd_mul_iff_left hp0).1 h4
  have hcop : IsCoprime ((p : ℤ) ^ 3) (((r + 5 : ℕ) : ℤ) * (D : ℤ)) := by
    apply IsCoprime.pow_left
    apply IsCoprime.mul_right
    · rw [hpZ.coprime_iff_not_dvd]; exact_mod_cast h3
    · rw [hpZ.coprime_iff_not_dvd]
      exact fun h => (Nat.Prime.coprime_iff_not_dvd hp).1 hcopD (by exact_mod_cast h)
  have h6 : (p : ℤ) ^ 3 ∣ (A : ℤ) := hcop.dvd_of_dvd_mul_left h5
  exact_mod_cast h6

end OMA.A284760L

theorem OMA.solution : OMA.R_oeis_a284760_R1_H4_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a284760_R1_H4_R1_H2_R1_H2_R1.H1
  intro p hp hp7 hdiv
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  refine OMA.A284760L.lemL p (p - 3) hp (by omega) (by omega) ?_ ?_ ?_ ?_ hdiv
  · obtain ⟨k, hk⟩ := hodd; exact ⟨k - 1, by omega⟩
  · intro h; have := Nat.le_of_dvd (by omega) h; omega
  · rw [show p - 3 - 2 = p - 5 by omega]
    intro h; have := Nat.le_of_dvd (by omega) h; omega
  · rw [show p - 3 + 1 = p - 2 by omega]
    intro h; have := Nat.le_of_dvd (by omega) h; omega
