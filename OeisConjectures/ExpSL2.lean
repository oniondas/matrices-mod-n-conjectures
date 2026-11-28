import Mathlib
import OeisConjectures.ExpGL2

/-!
# A327569: the exponent of `SL(2, ZMod (p^e))`

`exp SL(2, ZMod (p^e)) = p^e (p^2 - 1) / 2` for odd `p`, and `3 * 2^e` for `p = 2`.

Upper bound (odd `p`): the characteristic polynomial `X^2 - tX + 1` of `M ∈ SL₂(F_p)` divides
`X^m - 1` with `m = p (p^2-1)/2`. If it is irreducible, its root `α` in `F_{p^2}` satisfies
either `α^p = α` (so `α^(p-1) = 1`) or `α^p` is the other root, and then `α^(p+1) = α α^p = 1`.
If it splits with roots `a ≠ b` both divide `X^(p-1) - 1`; a double root `a = ±1` gives
`(X-a)^2 ∣ (X^2-1)^p = X^(2p) - 1`. Then the kernel of reduction contributes `p^(e-1)`.
Lower bound: `J = [[1,1],[0,1]]` (order `p^e`), `diag(g, g⁻¹)` (order `p-1`) and a norm-one
element of `F_{p^2}ˣ` of order `p+1`, lifted from `SL₂(F_p)` to `SL₂(ZMod p^e)`.
-/

namespace ExpSL2

open Polynomial Matrix
open ExpGL2 (Mat pow_pow_one_add pow_cube orderOf_J)

variable (p : ℕ) [hp : Fact p.Prime]

/-- the root of a unit-norm quadratic in its splitting field: `α^m = 1`. -/
lemma root_pow (k : ℕ) (hk : p = 2 * k + 1) (t : ZMod p) :
    (X ^ 2 - C t * X + 1 : (ZMod p)[X]) ∣ X ^ (p * (2 * k * (k + 1))) - 1 := by
  set χ : (ZMod p)[X] := X ^ 2 - C t * X + 1 with hχ
  have hd : χ.natDegree = 2 := by rw [hχ]; compute_degree!
  have hm : χ.Monic := by rw [hχ]; monicity!
  have hm1 : p - 1 ∣ p * (2 * k * (k + 1)) := ⟨p * (k + 1), by rw [hk]; simp; ring⟩
  have hm2 : p + 1 ∣ p * (2 * k * (k + 1)) := ⟨p * k, by rw [hk]; ring⟩
  have hm3 : 2 * p ∣ p * (2 * k * (k + 1)) := ⟨k * (k + 1), by ring⟩
  have hlin : ∀ a : ZMod p, a ≠ 0 → X - C a ∣ (X ^ (p * (2 * k * (k + 1))) - 1 : (ZMod p)[X]) := by
    intro a ha
    rw [dvd_iff_isRoot]
    obtain ⟨c, hc⟩ := hm1
    simp [IsRoot, hc, pow_mul, ZMod.pow_card_sub_one_eq_one ha]
  by_cases hirr : Irreducible χ
  · have := Fact.mk hirr
    set K := AdjoinRoot χ
    set α := AdjoinRoot.root χ
    set T := algebraMap (ZMod p) K t
    have hev : ∀ x : K, aeval x χ = x ^ 2 - T * x + 1 := fun x => by
      show aeval x (X ^ 2 - C t * X + 1 : (ZMod p)[X]) = _
      simp [T]
    have h2 : aeval α χ = 0 := by
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    have hα : α ^ 2 - T * α + 1 = 0 := by rw [← hev]; exact h2
    have hαp : (α ^ p) ^ 2 - T * α ^ p + 1 = 0 := by
      have h1 : aeval (α ^ p) χ = (aeval α χ) ^ p := by
        rw [← expand_aeval, ZMod.expand_card, map_pow]
      rw [h2, zero_pow hp.out.ne_zero, hev] at h1
      exact h1
    have hunit : α * (T - α) = 1 := by linear_combination -hα
    have hαm : α ^ (p * (2 * k * (k + 1))) = 1 := by
      by_cases heq : α ^ p = α
      · have hα0 : α ≠ 0 := by rintro h; rw [h, zero_mul] at hunit; exact zero_ne_one hunit
        have : α ^ (p - 1) = 1 := by
          have h3 : α ^ (p - 1) * α = 1 * α := by
            rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le, heq, one_mul]
          exact mul_right_cancel₀ hα0 h3
        obtain ⟨c, hc⟩ := hm1
        rw [hc, pow_mul, this, one_pow]
      · have hsum : α ^ p + α = T := by
          have : (α ^ p - α) * (α ^ p + α - T) = 0 := by linear_combination hαp - hα
          rcases mul_eq_zero.1 this with h | h
          · exact absurd (sub_eq_zero.1 h) heq
          · exact sub_eq_zero.1 h
        have : α ^ (p + 1) = 1 := by
          rw [pow_succ, mul_comm, ← hunit, ← hsum]; ring
        obtain ⟨c, hc⟩ := hm2
        rw [hc, pow_mul, this, one_pow]
    rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq]
    simp only [map_sub, map_pow, aeval_X, map_one]
    exact sub_eq_zero.2 hαm
  · obtain ⟨a, ha⟩ : ∃ a, IsRoot χ a := by
      by_contra h
      push Not at h
      exact hirr (irreducible_of_degree_le_three_of_not_isRoot
        (by rw [hd]; decide) h)
    set q := χ /ₘ (X - C a)
    have hq : (X - C a) * q = χ := mul_divByMonic_eq_iff_isRoot.2 ha
    have hqm : q.Monic := (monic_X_sub_C a).of_mul_monic_left (by rw [hq]; exact hm)
    have hqd : q.natDegree = 1 := by
      have := congrArg natDegree hq
      rw [(monic_X_sub_C a).natDegree_mul hqm, natDegree_X_sub_C, hd] at this
      omega
    set b := -q.coeff 0
    have hqe : q = X - C b := by
      rw [eq_X_add_C_of_natDegree_le_one hqd.le]
      have : q.coeff 1 = 1 := by rw [← hqd]; exact hqm.leadingCoeff
      rw [this]; simp [b, sub_eq_add_neg]
    have hab : a * b = 1 := by
      have := congrArg (fun f => f.coeff 0) hq
      rw [hqe, hχ] at this
      simp at this
      linear_combination this
    have ha0 : a ≠ 0 := by rintro h; rw [h, zero_mul] at hab; exact zero_ne_one hab
    have hb0 : b ≠ 0 := by rintro h; rw [h, mul_zero] at hab; exact zero_ne_one hab
    rw [← hq, hqe]
    by_cases hne : a = b
    · rw [← hne] at hab ⊢
      have ha2 : a ^ 2 = 1 := by rw [sq]; exact hab
      have h1 : X - C a ∣ (X ^ 2 - 1 : (ZMod p)[X]) := by
        rw [dvd_iff_isRoot]; simp [IsRoot, ha2]
      have h2 : (X - C a) ^ 2 ∣ (X ^ 2 - 1 : (ZMod p)[X]) ^ p :=
        (pow_dvd_pow _ hp.out.two_le).trans (pow_dvd_pow_of_dvd h1 p)
      rw [sub_pow_char (p := p), one_pow, ← pow_mul, mul_comm] at h2
      rw [← sq]
      refine h2.trans ?_
      obtain ⟨c, hc⟩ := hm3
      rw [hc, pow_mul (X : (ZMod p)[X]) (2 * p) c]
      rw [mul_comm p 2]; simpa using sub_dvd_pow_sub_pow (X ^ (2 * p) : (ZMod p)[X]) 1 c
    · have hcop : IsCoprime (X - C a) (X - C b) :=
        isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 hne).isUnit
      exact hcop.mul_dvd (hlin a ha0) (hlin b hb0)

/-- Every `M ∈ SL₂(F_p)`, `p = 2k+1`, satisfies `M^(p(p^2-1)/2) = 1`. -/
lemma sl_pow (k : ℕ) (hk : p = 2 * k + 1) (M : Matrix (Fin 2) (Fin 2) (ZMod p))
    (hM : M.det = 1) : M ^ (p * (2 * k * (k + 1))) = 1 := by
  obtain ⟨r, hr⟩ := root_pow p k hk M.trace
  have hc : M.charpoly = X ^ 2 - C M.trace * X + 1 := by
    rw [charpoly_fin_two, hM, C_1]
  have := congrArg (aeval M) hr
  rw [map_mul, ← hc, aeval_self_charpoly, zero_mul] at this
  simpa [sub_eq_zero] using this

/-- Over `F_2`, every invertible `2×2` matrix satisfies `M^6 = 1`. -/
lemma two_pow_six (M : Matrix (Fin 2) (Fin 2) (ZMod 2)) (hM : IsUnit M) : M ^ 6 = 1 := by
  have h := pow_cube 2 M
  have hu : IsUnit (M ^ 2) := hM.pow 2
  have : M ^ 6 * M ^ 2 = 1 * M ^ 2 := by rw [← pow_add, one_mul]; exact h
  exact hu.mul_left_inj.1 this

/-- If `Y^N ≡ 1 (mod p)` then `Y^(N p^(e-1)) = 1` in `M₂(ZMod p^e)`. -/
lemma lift_pow (e : ℕ) (he : 1 ≤ e) (Y : Mat (p ^ e)) (N : ℕ)
    (hY : (ZMod.castHom (dvd_pow_self p (by omega : e ≠ 0)) (ZMod p)).mapMatrix (Y ^ N) = 1) :
    Y ^ (N * p ^ (e - 1)) = 1 := by
  have hdvd : p ∣ p ^ e := dvd_pow_self p (by omega)
  set π : Mat (p ^ e) →+* Matrix (Fin 2) (Fin 2) (ZMod p) := (ZMod.castHom hdvd (ZMod p)).mapMatrix
  set Z := Y ^ N
  have hent : ∀ i j, (p : ZMod (p ^ e)) ∣ (Z - 1) i j := by
    intro i j
    have h0 : ZMod.castHom hdvd (ZMod p) ((Z - 1) i j) = 0 := by
      have hπ : π (Z - 1) = 0 := by rw [map_sub, hY, map_one, sub_self]
      have := congrArg (fun N => N i j) hπ
      simp only [π, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.zero_apply] at this
      exact this
    set x := (Z - 1) i j
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff] at h0
    obtain ⟨w, hw⟩ := h0
    refine ⟨(w : ZMod (p ^ e)), ?_⟩
    rw [← ZMod.natCast_zmod_val x, hw]; push_cast; ring
  choose w hw using hent
  have hZW : Z = 1 + (p : Mat (p ^ e)) * Matrix.of w := by
    ext i j
    have := hw i j
    simp only [Matrix.sub_apply] at this
    have hm : ((p : Mat (p ^ e)) * Matrix.of w) i j = p * w i j := by
      rw [show (p : Mat (p ^ e)) = Matrix.diagonal (fun _ => (p : ZMod (p ^ e))) from
        (Matrix.diagonal_natCast' _).symm, Matrix.diagonal_mul, Matrix.of_apply]
    rw [Matrix.add_apply, hm, ← this]; ring
  obtain ⟨W', hW'⟩ := pow_pow_one_add (A := Mat (p ^ e)) p (Matrix.of w) (e - 1)
  have hpe : (p : Mat (p ^ e)) ^ (e - 1 + 1) = 0 := by
    rw [Nat.sub_add_cancel he, ← Nat.cast_pow]
    simp
  rw [pow_mul]
  change Z ^ (p ^ (e - 1)) = 1
  rw [hZW, hW', hpe, zero_mul, add_zero]

/-- Every element of `SL₂(F_p)` lifts to `SL₂(ZMod p^e)`. -/
lemma lift_SL (e : ℕ) (he : 1 ≤ e) (S : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) :
    ∃ T : Matrix.SpecialLinearGroup (Fin 2) (ZMod (p ^ e)),
      Matrix.SpecialLinearGroup.map (ZMod.castHom (dvd_pow_self p (by omega : e ≠ 0)) (ZMod p)) T = S := by
  set f := ZMod.castHom (dvd_pow_self p (by omega : e ≠ 0)) (ZMod p)
  let T0 : Mat (p ^ e) := Matrix.of fun i j => (((S : Matrix (Fin 2) (Fin 2) (ZMod p)) i j).val :
    ZMod (p ^ e))
  have hT0 : f.mapMatrix T0 = S := by ext i j; simp [T0, f]
  have hd : f T0.det = 1 := by rw [RingHom.map_det, hT0, S.prop]
  have hu : IsUnit T0.det := by
    rw [← ZMod.natCast_zmod_val T0.det,
      ZMod.isUnit_natCast_iff_not_dvd_pow hp.out (by omega)]
    intro hdv
    have : f T0.det = 0 := by
      rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
      exact hdv
    rw [hd] at this; exact one_ne_zero this
  set d := hu.unit
  have hdd : (d : ZMod (p ^ e)) = T0.det := hu.unit_spec
  let T1 : Mat (p ^ e) := Matrix.diagonal ![((d⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)), 1] * T0
  have hdet : T1.det = 1 := by
    simp only [T1, det_mul, det_diagonal, Fin.prod_univ_two]
    simp [← hdd]
  refine ⟨⟨T1, hdet⟩, ?_⟩
  have hfd : f ((d⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) = 1 := by
    have h2 : f ((d⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) * f (d : ZMod (p ^ e)) = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    rwa [hdd, hd, mul_one] at h2
  apply Subtype.ext
  change f.mapMatrix T1 = S
  have hD : f.mapMatrix (Matrix.diagonal ![((d⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)), 1]) = 1 := by
    rw [RingHom.mapMatrix_apply, Matrix.diagonal_map (map_zero f), ← Matrix.diagonal_one]
    congr 1; funext i; fin_cases i
    · exact hfd
    · exact map_one f
  simp only [T1, map_mul, hD, hT0, one_mul]

/-- An element of `SL₂(F_p)` of order `p - 1`. -/
lemma exists_diag : ∃ S : Matrix.SpecialLinearGroup (Fin 2) (ZMod p), orderOf S = p - 1 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  let f : (ZMod p)ˣ →* Matrix.SpecialLinearGroup (Fin 2) (ZMod p) :=
    { toFun := fun u => ⟨Matrix.diagonal ![(u : ZMod p), ((u⁻¹ : (ZMod p)ˣ) : ZMod p)],
        by rw [det_diagonal, Fin.prod_univ_two]; exact u.mul_inv⟩
      map_one' := by
        apply Subtype.ext
        change Matrix.diagonal _ = 1
        rw [← Matrix.diagonal_one]; congr 1; funext i; fin_cases i <;> rfl
      map_mul' := fun u v => by
        apply Subtype.ext
        change Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
        rw [Matrix.diagonal_mul_diagonal]; congr 1; funext i; fin_cases i
        · rfl
        · change (((u * v)⁻¹ : (ZMod p)ˣ) : ZMod p) = ((u⁻¹ : (ZMod p)ˣ) : ZMod p) * ((v⁻¹ : (ZMod p)ˣ) : ZMod p)
          rw [mul_inv, Units.val_mul] }
  have hf : Function.Injective f := fun u v h => by
    have := congrArg (fun S : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) =>
      (S : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0) h
    exact Units.ext this
  refine ⟨f g, ?_⟩
  rw [orderOf_injective f hf, hg, Nat.card_units, Nat.card_zmod]

lemma sq_sub_one_eq : p ^ 2 - 1 = (p - 1) * (p + 1) := by
  have h1 : 1 ≤ p := hp.out.one_le
  have h2 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp.out.pos
  zify [h1, h2]; ring

/-- An element of `SL₂(F_p)` of order `p + 1` (a norm-one element of `F_{p^2}ˣ`). -/
lemma exists_norm_one : ∃ S : Matrix.SpecialLinearGroup (Fin 2) (ZMod p), orderOf S = p + 1 := by
  let K := GaloisField p 2
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Kˣ)
  have hcard : Nat.card Kˣ = p ^ 2 - 1 := by
    rw [Nat.card_units, GaloisField.card p 2 two_ne_zero]
  let b : Module.Basis (Fin 2) (ZMod p) K :=
    Module.finBasisOfFinrankEq (ZMod p) K (GaloisField.finrank p two_ne_zero)
  let L := Algebra.leftMulMatrix b
  set x : Kˣ := g ^ (p - 1)
  have hp1 : p - 1 ≠ 0 := by have := hp.out.two_le; omega
  have hx : orderOf x = p + 1 := by
    rw [orderOf_pow_of_dvd hp1 (by rw [hg, hcard, sq_sub_one_eq p]; exact dvd_mul_right _ _),
      hg, hcard, sq_sub_one_eq p, Nat.mul_div_cancel_left _ (by omega)]
  have hdet : (L (x : K)).det = 1 := by
    rw [← Algebra.norm_eq_matrix_det, Units.val_pow_eq_pow_val, map_pow]
    apply ZMod.pow_card_sub_one_eq_one
    rw [Algebra.norm_ne_zero_iff]
    exact g.ne_zero
  let S0 : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) := ⟨L x, hdet⟩
  refine ⟨S0, ?_⟩
  rw [← orderOf_injective _ Matrix.SpecialLinearGroup.coeMonoidHom_injective S0]
  have h := orderOf_injective (MonoidHom.ofClass L) (Algebra.leftMulMatrix_injective b)
    (x : K)
  rw [Matrix.SpecialLinearGroup.coeMonoidHom_apply]
  change orderOf (MonoidHom.ofClass L (x : K)) = _
  rw [h, orderOf_units, hx]

/-- The unipotent `J` as an element of `SL₂`. -/
def Jsl (n : ℕ) : Matrix.SpecialLinearGroup (Fin 2) (ZMod n) := ⟨ExpGL2.J n, by simp [ExpGL2.J, Matrix.det_fin_two]⟩

lemma orderOf_Jsl (e : ℕ) (he : 1 ≤ e) : orderOf (Jsl (p ^ e)) = p ^ e := by
  rw [← orderOf_injective Matrix.SpecialLinearGroup.coeMonoidHom Matrix.SpecialLinearGroup.coeMonoidHom_injective]
  exact orderOf_J p e he

/-- A327569(n): the exponent of `SL(2, ZMod n)`. -/
noncomputable def a (n : ℕ) : ℕ := Monoid.exponent (Matrix.SpecialLinearGroup (Fin 2) (ZMod n))

/-- `p^e`, `p - 1` and `p + 1` all divide `a (p^e)`. -/
lemma dvd_a (e : ℕ) (he : 1 ≤ e) : p ^ e ∣ a (p ^ e) ∧ p - 1 ∣ a (p ^ e) ∧ p + 1 ∣ a (p ^ e) := by
  have hl : ∀ S : Matrix.SpecialLinearGroup (Fin 2) (ZMod p), orderOf S ∣ a (p ^ e) := by
    intro S
    obtain ⟨T, hT⟩ := lift_SL p e he S
    rw [← hT]
    exact (orderOf_map_dvd _ T).trans (Monoid.order_dvd_exponent T)
  refine ⟨?_, ?_, ?_⟩
  · have := Monoid.order_dvd_exponent (Jsl (p ^ e)); rwa [orderOf_Jsl p e he] at this
  · obtain ⟨S, hS⟩ := exists_diag p; rw [← hS]; exact hl S
  · obtain ⟨S, hS⟩ := exists_norm_one p; rw [← hS]; exact hl S

/-- **A327569 conjecture, odd `p`.** `exp SL(2, ZMod (p^e)) = (p^2 - 1)/2 * p^e`. -/
theorem A327569_odd (hodd : p ≠ 2) (e : ℕ) (he : 1 ≤ e) :
    a (p ^ e) = (p ^ 2 - 1) / 2 * p ^ e := by
  obtain ⟨k, hk⟩ : ∃ k, p = 2 * k + 1 := by
    rcases hp.out.eq_two_or_odd' with h | ⟨k, hk⟩
    · exact absurd h hodd
    · exact ⟨k, hk⟩
  have hk1 : 1 ≤ k := by have := hp.out.two_le; omega
  have hm : (p ^ 2 - 1) / 2 = 2 * k * (k + 1) := by
    rw [hk]; rw [show (2 * k + 1) ^ 2 - 1 = 2 * (2 * k * (k + 1)) by ring_nf; omega]; omega
  rw [hm]
  apply Nat.dvd_antisymm
  · apply Monoid.exponent_dvd_iff_forall_pow_eq_one.2
    intro g
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    have := lift_pow p e he (g : Mat (p ^ e)) (p * (2 * k * (k + 1))) (by
      rw [map_pow]
      apply sl_pow p k hk
      rw [← RingHom.map_det, g.prop, map_one])
    have hpe : p ^ e = p * p ^ (e - 1) := by rw [← pow_succ']; congr 1; omega
    rw [show 2 * k * (k + 1) * p ^ e = p * (2 * k * (k + 1)) * p ^ (e - 1) by rw [hpe]; ring]
    rw [Matrix.SpecialLinearGroup.coe_pow, this]
    rfl
  obtain ⟨h1, h2, h3⟩ := dvd_a p e he
  have hcop : Nat.Coprime (2 * k * (k + 1)) (p ^ e) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm, hp.out.coprime_iff_not_dvd]
    intro h
    rcases (Nat.Prime.dvd_mul hp.out).1 h with h | h
    · rcases (Nat.Prime.dvd_mul hp.out).1 h with h | h
      · have := Nat.le_of_dvd (by norm_num) h; omega
      · have := Nat.le_of_dvd (by omega) h; omega
    · have := Nat.le_of_dvd (by omega) h; omega
  apply hcop.mul_dvd_of_dvd_of_dvd _ h1
  -- `2k ∣ A` and `2(k+1) ∣ A` give `2k(k+1) ∣ A`
  rw [show p - 1 = 2 * k by omega] at h2
  rw [show p + 1 = 2 * (k + 1) by omega] at h3
  obtain ⟨c, hc⟩ := h2
  rw [hc] at h3 ⊢
  have : k + 1 ∣ k * c := by
    have : 2 * (k + 1) ∣ 2 * (k * c) := by rw [← mul_assoc]; exact h3
    exact (Nat.mul_dvd_mul_iff_left (by norm_num)).1 this
  have : k + 1 ∣ c := Nat.Coprime.dvd_of_dvd_mul_left (by simp) this
  exact mul_dvd_mul_left (2 * k) this

/-- **A327569 conjecture, `p = 2`.** `exp SL(2, ZMod (2^e)) = 3 * 2^e`. -/
theorem A327569_two (e : ℕ) (he : 1 ≤ e) : a (2 ^ e) = 3 * 2 ^ e := by
  apply Nat.dvd_antisymm
  · apply Monoid.exponent_dvd_iff_forall_pow_eq_one.2
    intro g
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    have := lift_pow 2 e he (g : Mat (2 ^ e)) 6 (by
      rw [map_pow]
      apply two_pow_six
      rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det, g.prop, map_one]
      exact isUnit_one)
    have hpe : 2 ^ e = 2 * 2 ^ (e - 1) := by rw [← pow_succ']; congr 1; omega
    rw [show 3 * 2 ^ e = 6 * 2 ^ (e - 1) by rw [hpe]; ring]
    rw [Matrix.SpecialLinearGroup.coe_pow, this]
    rfl
  obtain ⟨h1, -, h3⟩ := dvd_a 2 e he
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.pow_right _ (by norm_num)) h3 h1

end ExpSL2
