import OMAReductions.R_oeis_a284760_R1_H3_R1_H3_R1_H2_R1_H3_R1

/-!
Step oeis-a284760.R1.H3.R1.H3.R1.H2.R1.H3.R1.H1: if p is a prime factor of the odd number n with
p - 1 ∤ n - 3 and p² ∣ ∑_{i<p} i^(n-3), then p² ∣ num(B_{n-3}) implies p³ ∣ ∑_{i<p} i^(n-3).

`lemA` (doubling map + Fermat, as in step oeis-a284760.R1.H3.R1.H3.R1.H2.R1.H1) gives
p - 1 ∤ n - 5, which also excludes p = 3 and n = 5. Then `lemL` (Faulhaber + von Staudt-Clausen
modulo p³) applies with m = n - 3, since p ∤ n - 2.
-/

open Finset

namespace OMA.A284760K

theorem fermat_aux (p s : ℕ) (hp : p.Prime) (y : ℤ) : (p : ℤ) ∣ y ^ (1 + (p - 1) * s) - y := by
  have e : y ^ (1 + (p - 1) * s) - y = y * ((y ^ (p - 1)) ^ s - 1) := by
    rw [pow_add, pow_one, pow_mul]; ring
  rw [e]
  by_cases hy : (p : ℤ) ∣ y
  · exact Dvd.dvd.mul_right hy _
  · apply Dvd.dvd.mul_left
    have hcop : IsCoprime y p := ((Nat.prime_iff_prime_int.1 hp).coprime_iff_not_dvd.2 hy).symm
    have h1 := Int.ModEq.pow_card_sub_one_eq_one hp hcop
    have h2 : (p : ℤ) ∣ y ^ (p - 1) - 1 := h1.symm.dvd
    have h3 := sub_dvd_pow_sub_pow (y ^ (p - 1)) 1 s
    rw [one_pow] at h3
    exact h2.trans h3

theorem gauss1 (h : ℕ) : 2 * ∑ i ∈ range h, (i : ℤ) = h * ((h : ℤ) - 1) := by
  induction h with
  | zero => simp
  | succ k ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring

theorem gauss2 (h : ℕ) : 2 * ∑ i ∈ range h, ((i : ℤ) + h + 1) = h * (3 * h + 1) := by
  rw [sum_add_distrib, sum_add_distrib, mul_add, mul_add, gauss1]
  simp
  ring

theorem split_odd_even (f : ℕ → ℤ) (h : ℕ) :
    ∑ i ∈ range (2 * h + 1), f i = f 0 + ∑ i ∈ range h, (f (2 * i + 1) + f (2 * i + 2)) := by
  induction h with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]
    have e : 2 * k + 1 + 1 = 2 * k + 2 := by ring
    rw [e]
    ring

theorem split_halves (f : ℕ → ℤ) (h : ℕ) :
    ∑ i ∈ range (2 * h + 1), f i =
      f 0 + ∑ i ∈ range h, f (i + 1) + ∑ i ∈ range h, f (i + h + 1) := by
  rw [show 2 * h + 1 = (h + 1) + h by ring, sum_range_add, sum_range_succ']
  have e : ∀ x, h + 1 + x = x + h + 1 := fun x => by ring
  simp only [e]
  ring

theorem lemA (n p : ℕ) (hodd : Odd n) (hp : p.Prime) (hpn : p ∣ n)
    (h3 : ¬ (p - 1) ∣ (n - 3)) (h5 : (p - 1) ∣ (n - 5)) :
    ¬ p ^ 2 ∣ ∑ i ∈ Finset.Ico 1 p, i ^ (n - 3) := by
  have hn0 : 0 < n := hodd.pos
  have hpn' : p ≤ n := Nat.le_of_dvd hn0 hpn
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 hpn)
  have hp3 : p ≠ 3 := by
    rintro rfl
    apply h3
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k - 1, by omega⟩
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    have h4 : p ≠ 4 := by rintro rfl; exact absurd hp (by norm_num)
    omega
  obtain ⟨s, hs⟩ := h5
  obtain ⟨h, hh⟩ : ∃ h, p = 2 * h + 1 := by
    obtain ⟨t, ht⟩ := hp.odd_of_ne_two hp2
    exact ⟨t, ht⟩
  set M : ℕ := 1 + (p - 1) * s with hM
  have hm : n - 3 = M + 1 := by omega
  intro hA
  have hP0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hPh : (p : ℤ) = 2 * h + 1 := by rw [hh]; push_cast; ring
  have hAZ : (p : ℤ) ^ 2 ∣ ∑ i ∈ range (2 * h + 1), (i : ℤ) ^ (M + 1) := by
    have h1 : ((p ^ 2 : ℕ) : ℤ) ∣ ((∑ i ∈ Finset.Ico 1 p, i ^ (n - 3) : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.2 hA
    rw [hm] at h1
    push_cast at h1
    rw [← hh, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (show 0 < p by omega)]
    simpa using h1
  have hA1 := split_odd_even (fun i => (i : ℤ) ^ (M + 1)) h
  have hA2 := split_halves (fun i => (i : ℤ) ^ (M + 1)) h
  push_cast at hA1 hA2
  simp only [zero_pow (Nat.succ_ne_zero M), zero_add] at hA1 hA2
  set A : ℤ := ∑ i ∈ range (2 * h + 1), (i : ℤ) ^ (M + 1) with hAdef
  set T : ℤ := ∑ i ∈ range h, ((i : ℤ) + h + 1) ^ M with hTdef
  set L : ℤ := ∑ i ∈ range h, ((i : ℤ) + h + 1) with hLdef
  have hΔ : (p : ℤ) ^ 2 ∣ ∑ i ∈ range h, ((2 * (i : ℤ) + 1) ^ (M + 1) -
      (2 * ((i : ℤ) + h + 1)) ^ (M + 1) + (M + 1) * p * (2 * ((i : ℤ) + h + 1)) ^ M) := by
    apply Finset.dvd_sum
    intro i _
    have := sq_dvd_add_pow_sub_sub (-(p : ℤ)) (2 * ((i : ℤ) + h + 1)) (M + 1)
    rw [neg_sq, show 2 * ((i : ℤ) + h + 1) + -(p : ℤ) = 2 * (i : ℤ) + 1 by rw [hPh]; ring,
      Nat.add_sub_cancel] at this
    have e : (2 * (i : ℤ) + 1) ^ (M + 1) - (2 * ((i : ℤ) + h + 1)) ^ M * -(p : ℤ) *
        ((M + 1 : ℕ) : ℤ) - (2 * ((i : ℤ) + h + 1)) ^ (M + 1) =
        (2 * (i : ℤ) + 1) ^ (M + 1) - (2 * ((i : ℤ) + h + 1)) ^ (M + 1) +
        (M + 1) * p * (2 * ((i : ℤ) + h + 1)) ^ M := by push_cast; ring
    rwa [e] at this
  have hkey : A - 2 ^ (M + 1) * A + (M + 1) * p * 2 ^ M * T =
      ∑ i ∈ range h, ((2 * (i : ℤ) + 1) ^ (M + 1) -
      (2 * ((i : ℤ) + h + 1)) ^ (M + 1) + (M + 1) * p * (2 * ((i : ℤ) + h + 1)) ^ M) := by
    have hpt : ∀ i : ℕ, (2 * (i : ℤ) + 1) ^ (M + 1) - (2 * ((i : ℤ) + h + 1)) ^ (M + 1) +
        (M + 1) * p * (2 * ((i : ℤ) + h + 1)) ^ M =
        ((2 * (i : ℤ) + 1) ^ (M + 1) + (2 * (i : ℤ) + 2) ^ (M + 1)) -
        2 ^ (M + 1) * ((i : ℤ) + 1) ^ (M + 1) - 2 ^ (M + 1) * ((i : ℤ) + h + 1) ^ (M + 1) +
        (M + 1) * p * 2 ^ M * ((i : ℤ) + h + 1) ^ M := fun i => by
      rw [show (2 * (i : ℤ) + 2) = 2 * ((i : ℤ) + 1) by ring]
      simp only [mul_pow]
      ring
    rw [Finset.sum_congr rfl (fun i _ => hpt i)]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    nth_rewrite 1 [hA1]
    rw [hA2, Finset.sum_add_distrib]
    ring
  have hX : (p : ℤ) ^ 2 ∣ (M + 1) * p * 2 ^ M * T := by
    have e : (M + 1) * p * 2 ^ M * T = (A - 2 ^ (M + 1) * A + (M + 1) * p * 2 ^ M * T) -
        (A - 2 ^ (M + 1) * A) := by ring
    rw [e, hkey]
    exact dvd_sub hΔ (dvd_sub hAZ (Dvd.dvd.mul_left hAZ _))
  have hX' : (p : ℤ) ∣ (M + 1) * 2 ^ M * T := by
    have : (p : ℤ) * p ∣ ((M + 1) * 2 ^ M * T) * p := by
      have e : ((M + 1) * 2 ^ M * T) * (p : ℤ) = (M + 1) * p * 2 ^ M * T := by ring
      rw [e, ← sq]; exact hX
    exact (mul_dvd_mul_iff_right hP0).1 this
  have hT : (p : ℤ) ∣ T - L := by
    rw [hTdef, hLdef, ← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun i _ => fermat_aux p s hp _
  have hL : 8 * L - 1 = p * (6 * h - 1) := by
    have g := gauss2 h
    rw [hPh]
    linear_combination 4 * g
  have h8 : (p : ℤ) ∣ 8 * T - 1 := by
    have e : 8 * T - 1 = 8 * (T - L) + (8 * L - 1) := by ring
    rw [e, hL]
    exact dvd_add (Dvd.dvd.mul_left hT _) (dvd_mul_right _ _)
  have hc : (p : ℤ) ∣ (M + 1) * 2 ^ M := by
    have e : ((M : ℤ) + 1) * 2 ^ M = 8 * ((M + 1) * 2 ^ M * T) - (M + 1) * 2 ^ M * (8 * T - 1) := by
      ring
    rw [e]
    exact dvd_sub (Dvd.dvd.mul_left hX' _) (Dvd.dvd.mul_left h8 _)
  have h2M : (p : ℤ) ∣ 2 ^ M - 2 := fermat_aux p s hp 2
  have hn3 : (p : ℤ) ∣ ((M : ℤ) + 1) + 3 := by
    have e : ((M : ℤ) + 1) + 3 = (n : ℤ) := by
      have : n = M + 1 + 3 := by omega
      rw [this]; push_cast; ring
    rw [e]; exact_mod_cast hpn
  have h6 : (p : ℤ) ∣ 6 := by
    have e : (6 : ℤ) = 2 * (((M : ℤ) + 1) + 3) + (M + 1) * (2 ^ M - 2) - (M + 1) * 2 ^ M := by ring
    rw [e]
    exact dvd_sub (dvd_add (Dvd.dvd.mul_left hn3 _) (Dvd.dvd.mul_left h2M _)) hc
  have h6' : p ∣ 6 := by exact_mod_cast h6
  have := Nat.le_of_dvd (by norm_num) h6'
  rcases (show p = 5 ∨ p = 6 by omega) with rfl | rfl
  · exact absurd h6' (by norm_num)
  · exact absurd hp (by norm_num)

end OMA.A284760K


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

theorem OMA.solution : OMA.R_oeis_a284760_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
  unfold OMA.R_oeis_a284760_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1
  intro n p hodd hp hpn h3 hA hdiv
  have h5 : ¬ (p - 1) ∣ (n - 5) := fun h => OMA.A284760K.lemA n p hodd hp hpn h3 h hA
  have hn0 : 0 < n := hodd.pos
  have hpn' : p ≤ n := Nat.le_of_dvd hn0 hpn
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 hpn)
  have hp3 : p ≠ 3 := by
    rintro rfl
    apply h3
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k - 1, by omega⟩
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    have h4 : p ≠ 4 := by rintro rfl; exact absurd hp (by norm_num)
    omega
  have hn7 : 7 ≤ n := by
    obtain ⟨k, hk⟩ := hodd
    rcases (show n = 5 ∨ 7 ≤ n by omega) with h | h
    · exact absurd (by rw [h]; exact dvd_zero _) h5
    · exact h
  refine OMA.A284760L.lemL p (n - 3) hp hp5 (by omega) ?_ h3 ?_ ?_ hdiv
  · obtain ⟨k, hk⟩ := hodd; exact ⟨k - 1, by omega⟩
  · rwa [show n - 3 - 2 = n - 5 by omega]
  · rw [show n - 3 + 1 = n - 2 by omega]
    intro h
    have h2 : p ∣ n - (n - 2) := Nat.dvd_sub hpn h
    rw [show n - (n - 2) = 2 by omega] at h2
    have := Nat.le_of_dvd (by norm_num) h2
    omega
