import OMAReductions.R_Erdos1003_erdos_1003_R1_H2_R2

/-!
# Squarefree-Support Transport for Adjacent Equal Totients (Erdős #1003)

Proves `OMA.R_Erdos1003_erdos_1003_R1_H2_R2.H1`: given squarefree `R, S` with `g = gcd(φ R, φ S)`,
`u = φ R / g`, `v = φ S / g`, prime-factor inclusions `v.primeFactors ⊆ R.primeFactors` and
`u.primeFactors ⊆ S.primeFactors`, and `R * v + 1 = S * u`, Euler's totient product formula yields
`0 < R * v`, `R * S ≤ (R * v) * (R * v + 1)`, and `φ (R * v) = φ (R * v + 1)`.
-/

private lemma totient_mul_of_primeFactors_subset {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hsub : b.primeFactors ⊆ a.primeFactors) :
    (a * b).totient = a.totient * b := by
  have hpf : (a * b).primeFactors = a.primeFactors := by
    rw [Nat.primeFactors_mul ha hb, Finset.union_eq_left.mpr hsub]
  have hprod_pos : 0 < ∏ p ∈ a.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  apply Nat.eq_of_mul_eq_mul_right hprod_pos
  calc
    (a * b).totient * ∏ p ∈ a.primeFactors, p
        = (a * b).totient * ∏ p ∈ (a * b).primeFactors, p := by rw [hpf]
    _ = a * b * ∏ p ∈ (a * b).primeFactors, (p - 1) := Nat.totient_mul_prod_primeFactors (a * b)
    _ = (a * ∏ p ∈ a.primeFactors, (p - 1)) * b := by rw [hpf]; ring
    _ = (a.totient * ∏ p ∈ a.primeFactors, p) * b := by rw [← Nat.totient_mul_prod_primeFactors a]
    _ = a.totient * b * ∏ p ∈ a.primeFactors, p := by ring

theorem OMA.solution : OMA.R_Erdos1003_erdos_1003_R1_H2_R2.H1 := by
  intro R S hR hS g u v hv hu hEq
  have hR0 : R ≠ 0 := hR.ne_zero
  have hS0 : S ≠ 0 := hS.ne_zero
  have hRpos : 0 < R := Nat.pos_of_ne_zero hR0
  have hSpos : 0 < S := Nat.pos_of_ne_zero hS0
  have hφR : 0 < R.totient := Nat.totient_pos.mpr hRpos
  have hφS : 0 < S.totient := Nat.totient_pos.mpr hSpos
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ hφR
  have hgR : g ∣ R.totient := Nat.gcd_dvd_left _ _
  have hgS : g ∣ S.totient := Nat.gcd_dvd_right _ _
  have hupos : 0 < u := Nat.div_pos (Nat.le_of_dvd hφR hgR) hgpos
  have hvpos : 0 < v := Nat.div_pos (Nat.le_of_dvd hφS hgS) hgpos
  refine ⟨Nat.mul_pos hRpos hvpos, ?_, ?_⟩
  · rw [hEq]
    exact Nat.mul_le_mul (Nat.le_mul_of_pos_right R hvpos) (Nat.le_mul_of_pos_right S hupos)
  · rw [hEq, totient_mul_of_primeFactors_subset hR0 hvpos.ne' hv,
      totient_mul_of_primeFactors_subset hS0 hupos.ne' hu]
    calc
      R.totient * v = (g * u) * v := by rw [Nat.mul_div_cancel' hgR]
      _ = (g * v) * u := by ring
      _ = S.totient * u := by rw [Nat.mul_div_cancel' hgS]
