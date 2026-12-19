import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R4_H2_R1_H1_R1_H2_R1

import Mathlib


-- Credit: @tharunekam

namespace GaussianProduct

private theorem coprime_factor (r a b : Nat) (hr : r ∣ a) (hab : a.Coprime b) : r.Coprime b := by
  have d : r.gcd b ∣ a.gcd b := Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left _ _) hr) (Nat.gcd_dvd_right _ _)
  change a.gcd b=1 at hab
  rw [hab] at d
  change r.gcd b=1
  exact Nat.dvd_one.mp d

theorem norm_split {a b r s : Nat} (ha : 0<a) (hb : 0<b) (hc:a.Coprime b)
    (hr:r∣a^2) (hs:s∣b^2) (eq:r*s=a*b) : r=a ∧ s=b := by
  have rb := coprime_factor r (a^2) b hr (hc.pow_left 2)
  have sa := coprime_factor s (b^2) a hs (hc.symm.pow_left 2)
  have rd : r∣a := rb.dvd_of_dvd_mul_right ⟨s,eq.symm⟩
  have sd : s∣b := sa.dvd_of_dvd_mul_left ⟨r,by rw [←eq,Nat.mul_comm]⟩
  have rle := Nat.le_of_dvd ha rd
  have sle := Nat.le_of_dvd hb sd
  have ra : r=a := by
    by_cases h : r=a
    · exact h
    · have rlt : r<a := by omega
      have h₁ := Nat.mul_le_mul_left r sle
      have h₂ := Nat.mul_lt_mul_of_pos_right rlt hb
      omega
  subst r
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left ha eq⟩

end GaussianProduct

namespace GaussianProduct

private def unitRoot (i : Fin 4) : GaussianInt :=
  ![(⟨1, 0⟩ : GaussianInt), ⟨-1, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩] i

private theorem unitRoot_cover (z : GaussianInt) (hz : z.norm = 1) :
    ∃ i : Fin 4, unitRoot i = z := by
  obtain ⟨a,b⟩ := z
  have h : a ^ 2 + b ^ 2 = 1 := by
    calc
      a ^ 2 + b ^ 2 = (⟨a,b⟩ : GaussianInt).norm := by rw [Zsqrtd.norm]; ring
      _ = 1 := hz
  have al : -1 ≤ a := by nlinarith [sq_nonneg (a + 1), sq_nonneg b]
  have au : a ≤ 1 := by nlinarith [sq_nonneg (a - 1), sq_nonneg b]
  have bl : -1 ≤ b := by nlinarith [sq_nonneg (b + 1), sq_nonneg a]
  have bu : b ≤ 1 := by nlinarith [sq_nonneg (b - 1), sq_nonneg a]
  have four : (a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 0) ∨
      (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = -1) := by
    interval_cases a <;> interval_cases b <;> norm_num at *
  rcases four with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩

noncomputable def unitEquivFin4 : GaussianIntˣ ≃ Fin 4 := by
  classical
  have unit (i : Fin 4) : IsUnit (unitRoot i) := by
    apply (Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) _).mp
    fin_cases i <;> decide
  let f (i : Fin 4) : GaussianIntˣ := (unit i).unit
  have fv (i : Fin 4) : (f i : GaussianInt) = unitRoot i := (unit i).unit_spec
  have distinct : Function.Injective unitRoot := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  refine (Equiv.ofBijective f ⟨?_, ?_⟩).symm
  · intro i j hij
    apply distinct
    exact (fv i).symm.trans ((congrArg (fun u : GaussianIntˣ => u.val) hij).trans (fv j))
  · intro u
    have hn := (Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) u.val).mpr u.isUnit
    obtain ⟨i,hi⟩ := unitRoot_cover u.val hn
    exact ⟨i, Units.ext ((fv i).trans hi)⟩

theorem coprime_of_norms {a b : ℕ} (hab : a.Coprime b) {x y : GaussianInt}
    (hx : x.norm = (a : ℤ)) (hy : y.norm = (b : ℤ)) : IsCoprime x y := by
  have hone : Nat.gcd a b = 1 := hab
  have bez := Nat.gcd_eq_gcd_ab a b
  rw [hone] at bez
  have hZ : IsCoprime (a : ℤ) (b : ℤ) := by
    refine ⟨Nat.gcdA a b, Nat.gcdB a b, ?_⟩
    simpa [mul_comm] using bez.symm
  have hG : IsCoprime (a : GaussianInt) (b : GaussianInt) := by
    simpa using hZ.map (Int.castRingHom GaussianInt)
  have divides (t : GaussianInt) (n : ℕ) (ht : t.norm = (n : ℤ)) :
      t ∣ (n : GaussianInt) := by
    refine ⟨star t, ?_⟩
    calc
      (n : GaussianInt) = ((t.norm : ℤ) : GaussianInt) := by rw [ht] <;> simp
      _ = t * star t := Zsqrtd.norm_eq_mul_conj t
  exact (hG.of_isCoprime_of_dvd_left (divides x a hx)).of_isCoprime_of_dvd_right (divides y b hy)

theorem unique_unit_twist {a b : ℕ} (hab : a.Coprime b) {x y x' y' : GaussianInt}
    (hx : x.norm = (a : ℤ)) (hy : y.norm = (b : ℤ))
    (hx' : x'.norm = (a : ℤ)) (hy' : y'.norm = (b : ℤ))
    (hn : x ≠ 0) (hp : x * y = x' * y') :
    ∃! u : GaussianIntˣ, x' = x * (u : GaussianInt) ∧ y = (u : GaussianInt) * y' := by
  have d : x ∣ x' :=
    (coprime_of_norms hab hx hy').dvd_of_dvd_mul_right ⟨y, hp.symm⟩
  have d' : x' ∣ x :=
    (coprime_of_norms hab hx' hy).dvd_of_dvd_mul_right ⟨y', hp⟩
  obtain ⟨u,hu⟩ := associated_of_dvd_dvd d d'
  have hyu : y = (u : GaussianInt) * y' := by
    apply mul_left_cancel₀ hn
    simpa only [← hu, mul_assoc] using hp
  refine ⟨u, ⟨hu.symm, hyu⟩, ?_⟩
  intro v hv
  apply Units.ext
  exact mul_left_cancel₀ hn (hv.1.symm.trans hu.symm)

end GaussianProduct

namespace GaussianProduct

abbrev Fiber (n : ℕ) := {z : GaussianInt // z.norm = (n : ℤ)}

private theorem norm_dvd_square {n : ℕ} {z : GaussianInt} (h : z ∣ (n : GaussianInt)) :
    z.norm.natAbs ∣ n ^ 2 := by
  obtain ⟨t, ht⟩ := h
  refine ⟨t.norm.natAbs, ?_⟩
  simpa [Int.natAbs_mul, pow_two] using congrArg (fun q : GaussianInt => q.norm.natAbs) ht

private theorem factorization {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    (w : Fiber (a*b)) : ∃ p : Fiber a × Fiber b, p.1.val * p.2.val = w.val := by
  have divides : w.val ∣ (a : GaussianInt) * (b : GaussianInt) := by
    refine ⟨star w.val, ?_⟩
    calc
      (a : GaussianInt) * (b : GaussianInt) = ((w.val.norm : ℤ) : GaussianInt) := by
        rw [w.property]
        simp
      _ = w.val * star w.val := Zsqrtd.norm_eq_mul_conj _
  obtain ⟨u,v,hu,hv,hw⟩ := exists_dvd_and_dvd_of_dvd_mul divides
  have zz := w.property
  rw [hw, Zsqrtd.norm_mul] at zz
  have nn : u.norm.natAbs * v.norm.natAbs = a * b := by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs zz
  obtain ⟨nu,nv⟩ := norm_split ha hb hc (norm_dvd_square hu) (norm_dvd_square hv) nn
  have ua : u.norm = (a : ℤ) := (GaussianInt.abs_natCast_norm u).symm.trans (congrArg (fun n : ℕ => (n : ℤ)) nu)
  have vb : v.norm = (b : ℤ) := (GaussianInt.abs_natCast_norm v).symm.trans (congrArg (fun n : ℕ => (n : ℤ)) nv)
  exact ⟨(⟨u,ua⟩, ⟨v,vb⟩), hw.symm⟩

private theorem unit_norm (u : GaussianIntˣ) : (u : GaussianInt).norm = 1 :=
  (Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) _).mpr u.isUnit

private def twist {a b : ℕ} (p : Fiber a × Fiber b) (u : GaussianIntˣ) : Fiber a × Fiber b :=
  (⟨p.1.val * (u : GaussianInt), by rw [Zsqrtd.norm_mul, p.1.property, unit_norm, mul_one]⟩,
   ⟨p.2.val * (↑(u⁻¹) : GaussianInt), by rw [Zsqrtd.norm_mul, p.2.property, unit_norm, mul_one]⟩)

private theorem twist_product {a b : ℕ} (p : Fiber a × Fiber b) (u : GaussianIntˣ) :
    (twist p u).1.val * (twist p u).2.val = p.1.val * p.2.val := by
  change (p.1.val * u.val) * (p.2.val * (↑(u⁻¹) : GaussianInt)) = _
  calc
    _ = (p.1.val * p.2.val) * ((u : GaussianInt) * ↑(u⁻¹)) := by ac_rfl
    _ = _ := by simp

private theorem positive_equiv {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) :
    ∃ e : (Fiber a × Fiber b) ≃ (Fiber (a*b) × Fin 4),
      ∀ p, (e p).1.val = p.1.val * p.2.val := by
  classical
  choose rep hrep using (factorization ha hb hc)
  let send (t : Fiber (a*b) × GaussianIntˣ) : Fiber a × Fiber b := twist (rep t.1) t.2
  have product (t : Fiber (a*b) × GaussianIntˣ) : (send t).1.val * (send t).2.val = t.1.val :=
    (twist_product (rep t.1) t.2).trans (hrep t.1)
  have nz (p : Fiber a) : p.val ≠ 0 := by
    intro h
    have hp := p.property
    rw [h, Zsqrtd.norm_zero] at hp
    omega
  have inj : Function.Injective send := by
    rintro ⟨z,u⟩ ⟨w,v⟩ h
    have zw : z=w := by
      apply Subtype.ext
      exact (product (z,u)).symm.trans ((congrArg (fun p : Fiber a × Fiber b => p.1.val * p.2.val) h).trans (product (w,v)))
    subst w
    refine congrArg (fun k : GaussianIntˣ => (z, k)) ?_
    apply Units.ext
    apply mul_left_cancel₀ (nz (rep z).1)
    exact congrArg (fun p : Fiber a × Fiber b => p.1.val) h
  have surj : Function.Surjective send := by
    intro p
    let z : Fiber (a*b) := ⟨p.1.val * p.2.val, by simp [p.1.property, p.2.property]⟩
    obtain ⟨u,hu,_⟩ := unique_unit_twist hc (rep z).1.property (rep z).2.property
      p.1.property p.2.property (nz (rep z).1) (hrep z)
    refine ⟨(z,u), Prod.ext (Subtype.ext hu.1.symm) (Subtype.ext ?_)⟩
    change (rep z).2.val * (↑(u⁻¹) : GaussianInt) = p.2.val
    calc
      _ = ((u : GaussianInt) * p.2.val) * ↑(u⁻¹) := congrArg (fun v : GaussianInt => v * ↑(u⁻¹)) hu.2
      _ = p.2.val * ((u : GaussianInt) * ↑(u⁻¹)) := by ac_rfl
      _ = _ := by simp
  let E := Equiv.ofBijective send ⟨inj, surj⟩
  refine ⟨E.symm.trans (Equiv.prodCongr (Equiv.refl _) unitEquivFin4), ?_⟩
  intro p
  change (E.symm p).1.val = p.1.val * p.2.val
  have h : send (E.symm p) = p := E.apply_symm_apply p
  exact (product (E.symm p)).symm.trans (congrArg (fun q : Fiber a × Fiber b => q.1.val * q.2.val) h)

private noncomputable def fiberOne : Fiber 1 ≃ Fin 4 := by
  classical
  let f (u : GaussianIntˣ) : Fiber 1 := ⟨u.val, unit_norm u⟩
  have inj : Function.Injective f := fun u v h => Units.ext (congrArg Subtype.val h)
  have surj : Function.Surjective f := by
    intro z
    obtain ⟨u,hu⟩ := (Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) z.val).mp z.property
    exact ⟨u, Subtype.ext hu⟩
  exact (Equiv.ofBijective f ⟨inj,surj⟩).symm.trans unitEquivFin4

theorem all_equiv (a b : ℕ) (hc : a.Coprime b) :
    ∃ e : (Fiber a × Fiber b) ≃ (Fiber (a*b) × Fin 4),
      ∀ p, (e p).1.val = p.1.val * p.2.val := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have hb : b=1 := by simpa using hc
    subst b
    refine ⟨Equiv.prodCongr (Equiv.refl _) fiberOne, ?_⟩
    intro p
    change p.1.val = p.1.val * p.2.val
    have hz : p.1.val=0 := GaussianInt.norm_eq_zero.mp p.1.property
    rw [hz,zero_mul]
  · rcases Nat.eq_zero_or_pos b with rfl | hb
    · have h : a=1 := by simpa using hc
      subst a
      refine ⟨(Equiv.prodComm _ _).trans (Equiv.prodCongr (Equiv.refl _) fiberOne), ?_⟩
      intro p
      change p.2.val = p.1.val * p.2.val
      have hz : p.2.val=0 := GaussianInt.norm_eq_zero.mp p.2.property
      rw [hz,mul_zero]
    · exact positive_equiv ha hb hc

end GaussianProduct

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R4_H2_R1_H1_R1_H2_R1.H1 := GaussianProduct.all_equiv
