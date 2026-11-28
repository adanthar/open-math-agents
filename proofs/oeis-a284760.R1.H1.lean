import OMAReductions.R_oeis_a284760_R1

/-!
Step H1 of reduction R1 for A284760: if `n ≡ 2 (mod 4)` then `n^4 ∤ ∑_{i=1}^{n-1} i^(n-2)`.

The sum is odd. For `n = 2` it is `1`. For `n = 4k + 2` with `k ≥ 1` the exponent `n - 2` is
positive, so `i^(n-2) ≡ i (mod 2)` and the sum is `≡ ∑_{i<n} i = n(n-1)/2 = (2k+1)(4k+1)`,
which is odd. Since `n` is even, `n^4` is even, so it cannot divide an odd number.
-/

namespace OMA.A284760H1

/-- In `ZMod 2`, `x^(m+1) = x`. -/
lemma zmod2_pow_succ (x : ZMod 2) (m : ℕ) : x ^ (m + 1) = x := by
  have hsq : ∀ y : ZMod 2, y * y = y := by decide
  induction m with
  | zero => rw [zero_add, pow_one]
  | succ m ih => rw [pow_succ, ih, hsq]

/-- `(∑_{1 ≤ i < n} i) · 2 = n (n - 1)`. -/
lemma sum_Ico_one_mul_two {n : ℕ} (hn : 0 < n) :
    (∑ i ∈ Finset.Ico 1 n, i) * 2 = n * (n - 1) := by
  rw [← Finset.sum_range_id_mul_two, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hn]
  simp

/-- For `n ≡ 2 (mod 4)`, the sum `∑_{1 ≤ i < n} i^(n-2)` is odd. -/
lemma odd_sum {n : ℕ} (hn : n % 4 = 2) : Odd (∑ i ∈ Finset.Ico 1 n, i ^ (n - 2)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 2 := ⟨n / 4, by omega⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · decide
  · have hexp : 4 * k + 2 - 2 = (4 * k - 1) + 1 := by omega
    have hS : (∑ i ∈ Finset.Ico 1 (4 * k + 2), i) = (2 * k + 1) * (4 * k + 1) := by
      have h2 := sum_Ico_one_mul_two (n := 4 * k + 2) (by omega)
      rw [show (4 * k + 2) * (4 * k + 2 - 1) = ((2 * k + 1) * (4 * k + 1)) * 2 by
        rw [show 4 * k + 2 - 1 = 4 * k + 1 by omega]; ring] at h2
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) h2
    rw [← ZMod.natCast_eq_one_iff_odd, Nat.cast_sum, hexp]
    simp_rw [Nat.cast_pow, zmod2_pow_succ]
    rw [← Nat.cast_sum, hS, ZMod.natCast_eq_one_iff_odd]
    exact Nat.odd_mul.2 ⟨⟨k, by ring⟩, ⟨2 * k, by ring⟩⟩

end OMA.A284760H1

theorem OMA.solution : OMA.R_oeis_a284760_R1.H1 := by
  unfold OMA.R_oeis_a284760_R1.H1
  intro n hn h0
  have hodd := OMA.A284760H1.odd_sum hn
  have h2 : 2 ∣ ∑ i ∈ Finset.Ico 1 n, i ^ (n - 2) :=
    dvd_trans (dvd_pow (show 2 ∣ n by omega) (by norm_num)) (Nat.dvd_of_mod_eq_zero h0)
  exact (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 h2)
