import OMAReductions.R_oeis_a284760_R1_H4_R1_H2_R1

/-!
Step oeis-a284760.R1.H4.R1.H2.R1.H1: for primes p ≥ 7, if p² does not divide the numerator of
B_{p-3}, then p⁴ does not divide S(p) = ∑_{i=1}^{p-1} i^(p-2).

Faulhaber (`sum_range_pow`) gives (p-1) S(p) = ∑_{k ≤ p-2} B_k C(p-1,k) p^(p-1-k).
By von Staudt-Clausen, (p-1)! B_k is an integer for k ≤ p-2 (`bern_int`). Multiplying by (p-1)!,
the terms k ≤ p-5 are p⁴ times integers, k = p-4 and k = p-2 vanish, and k = p-3 gives
c C(p-1,2) p² with c = (p-1)! B_{p-3}. If p⁴ ∣ S(p) then p² ∣ c, hence p² ∣ num(B_{p-3}).
-/

open Finset

namespace OMA.A284760B

theorem bern_int (p k : ℕ) (hk : k + 2 ≤ p) (hp3 : 3 ≤ p) :
    ∃ c : ℤ, ((p - 1).factorial : ℚ) * bernoulli k = c := by
  rcases Nat.even_or_odd k with ⟨j, hj⟩ | hodd
  · rcases Nat.eq_zero_or_pos j with rfl | hj0
    · have hk0 : k = 0 := by omega
      subst hk0
      exact ⟨(p - 1).factorial, by simp⟩
    · obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen j
      have hk2 : k = 2 * j := by omega
      subst hk2
      refine ⟨((p - 1).factorial : ℤ) * z -
        ∑ q ∈ range (2 * j + 2) with q.Prime ∧ (q - 1) ∣ 2 * j,
          (((p - 1).factorial / q : ℕ) : ℤ), ?_⟩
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
      have hdvd : q ∣ (p - 1).factorial := Nat.dvd_factorial hq0 (by omega)
      rw [Nat.cast_div hdvd (by exact_mod_cast hq0.ne')]
      ring
  · rcases (show k = 1 ∨ 1 < k by obtain ⟨t, rfl⟩ := hodd; omega) with rfl | hk1
    · have h2 : 2 ∣ (p - 1).factorial := Nat.dvd_factorial (by norm_num) (by omega)
      obtain ⟨d, hd⟩ := h2
      refine ⟨-(d : ℤ), ?_⟩
      rw [bernoulli_one, hd]
      push_cast
      ring
    · exact ⟨0, by rw [bernoulli_eq_zero_of_odd hodd hk1]; simp⟩

theorem main_thm (p : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p)
    (hB : ¬ (p : ℤ) ^ 2 ∣ (bernoulli (p - 3)).num) :
    (∑ i ∈ Finset.Ico 1 p, i ^ (p - 2)) % p ^ 4 ≠ 0 := by
  obtain ⟨n, hn⟩ : ∃ n, p = n + 5 := ⟨p - 5, by omega⟩
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨t, ht⟩ : Even n := by
    rcases hodd with ⟨s, hs⟩; exact ⟨s - 2, by omega⟩
  have e2 : p - 2 = n + 3 := by omega
  have e3 : p - 3 = n + 2 := by omega
  have e1 : p - 1 = n + 4 := by omega
  rw [e2]
  rw [e3] at hB
  have hpD : ¬ p ∣ (n + 4).factorial := by rw [hp.dvd_factorial]; omega
  have hC : ¬ p ∣ (n + 4).choose (n + 2) := by
    intro h
    apply hpD
    rw [← Nat.choose_mul_factorial_mul_factorial (show n + 2 ≤ n + 4 by omega)]
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_right h _) _
  set S : ℕ := ∑ i ∈ Finset.Ico 1 p, i ^ (n + 3) with hS_def
  have hS : (S : ℚ) = ∑ i ∈ range p, (i : ℚ) ^ (n + 3) := by
    rw [hS_def, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (show 0 < p by omega)]
    push_cast
    simp
  have hF := sum_range_pow p (n + 3)
  rw [show n + 3 + 1 = n + 4 from rfl] at hF
  set F : ℕ → ℚ := fun k => ((n + 4).factorial : ℚ) * bernoulli k * ((n + 4).choose k : ℚ) *
    (p : ℚ) ^ (n + 4 - k) with hF_def
  have hQ : ((n + 4 : ℕ) : ℚ) * ((n + 4).factorial : ℚ) * (S : ℚ) = ∑ k ∈ range (n + 4), F k := by
    rw [hS, hF, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h4 : ((n + 3 : ℕ) : ℚ) + 1 ≠ 0 := by positivity
    simp only [hF_def]
    field_simp
    push_cast
    ring
  have hsplit : ∑ k ∈ range (n + 4), F k =
      ∑ k ∈ range (n + 1), F k + F (n + 1) + F (n + 2) + F (n + 3) := by
    simp only [Finset.sum_range_succ]
  have hF1 : F (n + 1) = 0 := by
    simp only [hF_def]
    rw [bernoulli_eq_zero_of_odd ⟨t, by omega⟩ (by omega)]
    ring
  have hF3 : F (n + 3) = 0 := by
    simp only [hF_def]
    rw [bernoulli_eq_zero_of_odd ⟨t + 1, by omega⟩ (by omega)]
    ring
  have hlow : ∃ z : ℤ, ∑ k ∈ range (n + 1), F k = (p : ℚ) ^ 4 * z := by
    refine Finset.sum_induction F (fun x => ∃ z : ℤ, x = (p : ℚ) ^ 4 * z) ?_ ?_ ?_
    · rintro a b ⟨za, rfl⟩ ⟨zb, rfl⟩
      exact ⟨za + zb, by push_cast; ring⟩
    · exact ⟨0, by simp⟩
    · intro k hk
      have hk' : k < n + 1 := Finset.mem_range.1 hk
      obtain ⟨c, hc⟩ := bern_int p k (by omega) (by omega)
      rw [e1] at hc
      refine ⟨c * ((n + 4).choose k : ℤ) * (p : ℤ) ^ (n - k), ?_⟩
      simp only [hF_def]
      rw [hc, show n + 4 - k = 4 + (n - k) by omega, pow_add]
      push_cast
      ring
  obtain ⟨Z, hZ⟩ := hlow
  obtain ⟨c₂, hc₂⟩ := bern_int p (n + 2) (by omega) (by omega)
  rw [e1] at hc₂
  have hmid : F (n + 2) = (c₂ : ℚ) * ((n + 4).choose (n + 2) : ℚ) * (p : ℚ) ^ 2 := by
    simp only [hF_def]
    rw [hc₂, show n + 4 - (n + 2) = 2 by omega]
  have hZeq : ((n + 4 : ℕ) : ℤ) * ((n + 4).factorial : ℤ) * (S : ℤ) =
      (p : ℤ) ^ 4 * Z + c₂ * ((n + 4).choose (n + 2) : ℤ) * (p : ℤ) ^ 2 := by
    have := hQ
    rw [hsplit, hF1, hF3, hZ, hmid] at this
    exact_mod_cast (by rw [this]; ring : ((n + 4 : ℕ) : ℚ) * ((n + 4).factorial : ℚ) * (S : ℚ) =
      (p : ℚ) ^ 4 * Z + c₂ * ((n + 4).choose (n + 2) : ℚ) * (p : ℚ) ^ 2)
  intro hmod
  have hS4 : (p : ℤ) ^ 4 ∣ (S : ℤ) := by exact_mod_cast Nat.dvd_of_mod_eq_zero hmod
  have h1 : (p : ℤ) ^ 2 * (p : ℤ) ^ 2 ∣ (c₂ * ((n + 4).choose (n + 2) : ℤ)) * (p : ℤ) ^ 2 := by
    have : c₂ * ((n + 4).choose (n + 2) : ℤ) * (p : ℤ) ^ 2 =
        ((n + 4 : ℕ) : ℤ) * ((n + 4).factorial : ℤ) * (S : ℤ) - (p : ℤ) ^ 4 * Z := by
      rw [hZeq]; ring
    rw [this, show (p : ℤ) ^ 2 * (p : ℤ) ^ 2 = (p : ℤ) ^ 4 by ring]
    exact (Dvd.dvd.mul_left hS4 _).sub (dvd_mul_right _ _)
  have hp0 : (p : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hp.ne_zero)
  have h2 : (p : ℤ) ^ 2 ∣ c₂ * ((n + 4).choose (n + 2) : ℤ) :=
    (mul_dvd_mul_iff_right hp0).1 h1
  have hcopC : IsCoprime ((p : ℤ) ^ 2) ((n + 4).choose (n + 2) : ℤ) := by
    have : Nat.Coprime (p ^ 2) ((n + 4).choose (n + 2)) :=
      Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hC)
    have := Nat.isCoprime_iff_coprime.2 this
    push_cast at this
    exact this
  have h3 : (p : ℤ) ^ 2 ∣ c₂ := hcopC.dvd_of_dvd_mul_right h2
  have hnum : ((n + 4).factorial : ℤ) * (bernoulli (n + 2)).num =
      c₂ * ((bernoulli (n + 2)).den : ℤ) := by
    have hq : ((n + 4).factorial : ℚ) * ((bernoulli (n + 2)).num : ℚ) =
        (c₂ : ℚ) * ((bernoulli (n + 2)).den : ℚ) := by
      rw [← hc₂, mul_assoc, Rat.mul_den_eq_num]
    exact_mod_cast hq
  have hcopD : IsCoprime ((p : ℤ) ^ 2) ((n + 4).factorial : ℤ) := by
    have : Nat.Coprime (p ^ 2) ((n + 4).factorial) :=
      Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpD)
    have := Nat.isCoprime_iff_coprime.2 this
    push_cast at this
    exact this
  apply hB
  have h4 : (p : ℤ) ^ 2 ∣ ((n + 4).factorial : ℤ) * (bernoulli (n + 2)).num := by
    rw [hnum]; exact Dvd.dvd.mul_right h3 _
  exact hcopD.dvd_of_dvd_mul_left h4

end OMA.A284760B

theorem OMA.solution : OMA.R_oeis_a284760_R1_H4_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a284760_R1_H4_R1_H2_R1.H1
  intro p hp hp7 hB
  exact OMA.A284760B.main_thm p hp hp7 hB
