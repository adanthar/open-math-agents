import OMAReductions.R_oeis_a284760_R1_H3_R1_H3_R1_H2_R1

/-!
Step oeis-a284760.R1.H3.R1.H3.R1.H2.R1.H1: if p is a prime factor of the odd number n with
p - 1 ∤ n - 3 and p - 1 ∣ n - 5, then p² ∤ A = ∑_{i<p} i^(n-3).

Write p = 2h + 1 and m = n - 3 = M + 1, M = 1 + (p-1)s. Splitting {1, …, 2h} into odd and even
numbers, and the odd ones as 2(i+h+1) - p, the binomial theorem mod p² gives
  p² ∣ A - 2^m A + m p 2^(m-1) T,   T = ∑_{i<h} (i+h+1)^M.
If p² ∣ A this gives p ∣ m 2^(m-1) T. By Fermat T ≡ ∑_{i<h} (i+h+1) and 8 ∑_{i<h} (i+h+1) ≡ 1,
2^(m-1) ≡ 2 and m ≡ -3 (mod p), so p ∣ 6, impossible for p ≥ 5.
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

theorem OMA.solution : OMA.R_oeis_a284760_R1_H3_R1_H3_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a284760_R1_H3_R1_H3_R1_H2_R1.H1
  intro n p hodd hp hpn h3 h5
  exact OMA.A284760K.lemA n p hodd hp hpn h3 h5
