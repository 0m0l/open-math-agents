import OMAStatements.S_mo_381450
import Mathlib

-- Problem: mo-381450
-- Upstream: https://mathoverflow.net/questions/381450
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_381450
open OMA.S_mo_381450 Matrix

theorem blocks {R : Type} [CommRing R] {k r s : ℕ}
    (g : Matrix (Fin k ⊕ Fin r) (Fin k ⊕ Fin r) R)
    (g' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) R) (l : Rˣ) :
    (g * JBlock R k r s * g'.transpose = (l : R) • JBlock R k r s) ↔
      (g.toBlocks₂₁ = 0 ∧ g'.toBlocks₂₁ = 0 ∧
       g.toBlocks₁₁ * g'.toBlocks₁₁.transpose = (l : R) • (1 : Matrix (Fin k) (Fin k) R)) := by
  have he : g * JBlock R k r s * g'.transpose =
      fromBlocks (g.toBlocks₁₁ * g'.toBlocks₁₁.transpose)
      (g.toBlocks₁₁ * g'.toBlocks₂₁.transpose)
      (g.toBlocks₂₁ * g'.toBlocks₁₁.transpose)
      (g.toBlocks₂₁ * g'.toBlocks₂₁.transpose) := by
    conv_lhs =>
      rw [← fromBlocks_toBlocks g, ← fromBlocks_toBlocks g']
    simp [JBlock, fromBlocks_multiply, fromBlocks_transpose]
  have he' : (l : R) • JBlock R k r s =
      fromBlocks ((l : R) • (1 : Matrix (Fin k) (Fin k) R)) 0 0 0 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [JBlock]
  rw [he, he']
  constructor
  · intro h
    have hA := congrArg toBlocks₁₁ h
    have hB := congrArg toBlocks₁₂ h
    have hC := congrArg toBlocks₂₁ h
    change g.toBlocks₁₁ * g'.toBlocks₁₁.transpose = (l : R) • (1 : Matrix (Fin k) (Fin k) R) at hA
    change g.toBlocks₁₁ * g'.toBlocks₂₁.transpose = 0 at hB
    change g.toBlocks₂₁ * g'.toBlocks₁₁.transpose = 0 at hC
    have hdet : IsUnit (g.toBlocks₁₁.det * g'.toBlocks₁₁.transpose.det) := by
      rw [← Matrix.det_mul, hA, Matrix.det_smul]
      simpa using l.isUnit.pow k
    obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_of_mul_isUnit_left hdet)
    obtain ⟨v, hv⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_of_mul_isUnit_right hdet)
    refine ⟨?_, ?_, hA⟩
    · rw [← hv] at hC
      calc
        g.toBlocks₂₁ = g.toBlocks₂₁ * ((v : Matrix (Fin k) (Fin k) R) * ↑v⁻¹) := by simp
        _ = 0 := by rw [← Matrix.mul_assoc, hC, Matrix.zero_mul]
    · have ht : g'.toBlocks₂₁.transpose = 0 := by
        rw [← hu] at hB
        calc
          g'.toBlocks₂₁.transpose = ((↑u⁻¹ : Matrix (Fin k) (Fin k) R) * ↑u) * g'.toBlocks₂₁.transpose := by simp
          _ = 0 := by rw [Matrix.mul_assoc, hB, Matrix.mul_zero]
      simpa using congrArg Matrix.transpose ht
  · rintro ⟨h1, h2, h3⟩
    simp [h1, h2, h3]


theorem detrel {R : Type} [CommRing R] {k r s : ℕ} (h : StabH R k r s) :
    h.g.toBlocks₁₁.det * h.g.toBlocks₂₂.det = 1 ∧
    h.g'.toBlocks₁₁.det * h.g'.toBlocks₂₂.det = 1 ∧
    h.g.toBlocks₁₁.det * h.g'.toBlocks₁₁.det = (h.lam : R) ^ k ∧
    (r = 0 → h.g.toBlocks₂₂.det = 1 ∧ h.g.toBlocks₁₁.det = 1) ∧
    (s = 0 → h.g'.toBlocks₂₂.det = 1 ∧ h.g'.toBlocks₁₁.det = 1) ∧
    (r = 0 → s = 0 → (h.lam : R) ^ k = 1) := by
  obtain ⟨hc,hc',ha⟩ := (blocks h.g h.g' h.lam).mp h.stab_eq
  have h1 : h.g.toBlocks₁₁.det * h.g.toBlocks₂₂.det = 1 := by
    rw [← det_fromBlocks_zero₂₁ _ h.g.toBlocks₁₂, ← hc, fromBlocks_toBlocks, h.det_g]
  have h2 : h.g'.toBlocks₁₁.det * h.g'.toBlocks₂₂.det = 1 := by
    rw [← det_fromBlocks_zero₂₁ _ h.g'.toBlocks₁₂, ← hc', fromBlocks_toBlocks, h.det_g']
  have h3 : h.g.toBlocks₁₁.det * h.g'.toBlocks₁₁.det = (h.lam : R)^k := by
    simpa [Matrix.det_mul, det_transpose, det_smul] using congrArg Matrix.det ha
  have h4 : r = 0 → h.g.toBlocks₂₂.det = 1 ∧ h.g.toBlocks₁₁.det = 1 := by
    rintro rfl
    rw [det_isEmpty (A := h.g.toBlocks₂₂), mul_one] at h1
    exact ⟨det_isEmpty, h1⟩
  have h5 : s = 0 → h.g'.toBlocks₂₂.det = 1 ∧ h.g'.toBlocks₁₁.det = 1 := by
    rintro rfl
    rw [det_isEmpty (A := h.g'.toBlocks₂₂), mul_one] at h2
    exact ⟨det_isEmpty, h2⟩
  refine ⟨h1,h2,h3,h4,h5,?_⟩
  intro hr hs
  rw [← h3, (h4 hr).2, (h5 hs).2, mul_one]

def dm {R : Type} [CommRing R] (n : ℕ) (u : Rˣ) : Matrix (Fin n) (Fin n) R :=
  diagonal (fun i => if i.val = 0 then (u : R) else 1)

theorem det_dm {R : Type} [CommRing R] {n : ℕ} (u : Rˣ) (hn : n = 0 → u = 1) :
    (dm n u).det = (u : R) := by
  cases n with
  | zero => rw [det_isEmpty, hn rfl]; rfl
  | succ n =>
    rw [dm, det_diagonal, Fin.prod_univ_succ]
    simp

theorem dm_inv {R : Type} [CommRing R] (n : ℕ) (u : Rˣ) :
    dm n u * dm n u⁻¹ = 1 := by
  rw [dm, dm, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  split_ifs <;> simp

theorem hits {k r s : ℕ} (hk : 1 ≤ k) {R : Type} [CommRing R]
    (a b l d e : Rˣ) (h1 : a*d = 1) (h2 : b*e = 1) (h3 : a*b = l^k)
    (hd : r = 0 → d = 1) (he : s = 0 → e = 1) :
    ∃ h : StabH R k r s, h.lam = l ∧
      h.g.toBlocks₁₁.det = (a : R) ∧ h.g'.toBlocks₁₁.det = (b : R) ∧
      h.g.toBlocks₂₂.det = (d : R) ∧ h.g'.toBlocks₂₂.det = (e : R) := by
  let A := dm k a
  let B := (l : R) • (dm k a⁻¹).transpose
  let g := fromBlocks A (0 : Matrix (Fin k) (Fin r) R) 0 (dm r d)
  let g' := fromBlocks B (0 : Matrix (Fin k) (Fin s) R) 0 (dm s e)
  have ha : A.det = ↑a := det_dm a (by omega)
  have hb : B.det = ↑b := by
    have h : b = l^k * a⁻¹ := by rw [← h3, mul_comm a b, mul_assoc, mul_inv_cancel, mul_one]
    simp [B, det_dm _ (by omega : k = 0 → a⁻¹ = 1), h]
  have hg : g.det = 1 := by
    change (fromBlocks A (0 : Matrix (Fin k) (Fin r) R) 0 (dm r d)).det = 1
    rw [det_fromBlocks_zero₂₁, ha, det_dm d hd]
    exact congrArg Units.val h1
  have hg' : g'.det = 1 := by
    change (fromBlocks B (0 : Matrix (Fin k) (Fin s) R) 0 (dm s e)).det = 1
    rw [det_fromBlocks_zero₂₁, hb, det_dm e he]
    exact congrArg Units.val h2
  have hs : g * JBlock R k r s * g'.transpose = (l : R) • JBlock R k r s := by
    apply (blocks g g' l).mpr
    simp [g, g', A, B, dm_inv]
  exact ⟨⟨g,g',l,hg,hg',hs⟩,rfl, ha,hb,det_dm d hd,det_dm e he⟩


def ev {G : Type} [AddCommGroup G] (a b l d e : G) (w : CharWeight) : G :=
  w.1 • a + w.2.1 • b + w.2.2.1 • l + w.2.2.2.1 • d + w.2.2.2.2 • e

def admiss {G : Type} [AddCommGroup G] (k r s : ℕ) (a b l d e : G) : Prop :=
  a+d=0 ∧ b+e=0 ∧ a+b=k • l ∧ (r=0 → d=0) ∧ (s=0 → e=0)

def rel (k r s : ℕ) (w v : CharWeight) : Prop :=
  ∀ (G : Type) [AddCommGroup G] (a b l d e : G),
    admiss k r s a b l d e → ev a b l d e w = ev a b l d e v

theorem rel_iff {k r s : ℕ} (hk : 1 ≤ k) (w v : CharWeight) :
    CharEvalEq k r s w v ↔ rel k r s w v := by
  constructor
  · intro h G _ a b l d e H
    let f := (AddMonoidAlgebra.of ℤ G).toHomUnits
    have hf : Function.Injective f := by
      intro x y hxy
      apply AddMonoidAlgebra.of_injective (R := ℤ) (M := G)
      exact congrArg Units.val hxy
    let U (x : G) := f (Multiplicative.ofAdd x)
    have hadd (x y : G) : U (x+y) = U x * U y := map_mul f _ _
    have hzero : U 0 = 1 := map_one f
    have hn (x : G) (n : ℕ) : U (n • x) = U x ^ n := map_pow f _ _
    have hz (x : G) (n : ℤ) : U (n • x) = U x ^ n := map_zpow f _ _
    obtain ⟨h1,h2,h3,h4,h5⟩ := H
    obtain ⟨t,ht,ha,hb,hd,he⟩ := hits hk (U a) (U b) (U l) (U d) (U e)
      (by rw [← hadd,h1,hzero])
      (by rw [← hadd,h2,hzero])
      (by rw [← hadd,← hn,h3])
      (by intro hr; rw [h4 hr,hzero])
      (by intro hs; rw [h5 hs,hzero])
    have hh := h _ t (U a) (U b) (U d) (U e) ha.symm hb.symm hd.symm he.symm
    rw [ht] at hh
    apply Multiplicative.ofAdd.injective
    apply hf
    change U (ev a b l d e w) = U (ev a b l d e v)
    simpa only [ev,hadd,hz] using hh
  · intro h R _ t a b d e ha hb hd he
    obtain ⟨h1,h2,h3,h4,h5,_⟩ := detrel t
    rw [← ha,← hd] at h1
    rw [← hb,← he] at h2
    rw [← ha,← hb] at h3
    exact h (Additive Rˣ) a b t.lam d e
      ⟨Units.ext h1,Units.ext h2,Units.ext h3,
        fun hr => Units.ext (hd.trans (h4 hr).1),
        fun hs => Units.ext (he.trans (h5 hs).1)⟩

theorem ev_add {G : Type} [AddCommGroup G] (a b l d e : G) (w v : CharWeight) :
    ev a b l d e (cwAdd w v) = ev a b l d e w + ev a b l d e v := by
  simp only [ev,cwAdd,add_zsmul]
  abel

theorem ev_smul {G : Type} [AddCommGroup G] (a b l d e : G) (m : ℤ) (w : CharWeight) :
    ev a b l d e (cwSmul m w) = m • ev a b l d e w := by
  simp only [ev,cwSmul,mul_zsmul,smul_add]

theorem rel_add {k r s : ℕ} (hk : 1 ≤ k) (w v w' v' : CharWeight)
    (h : CharEvalEq k r s w v) (h' : CharEvalEq k r s w' v') :
    CharEvalEq k r s (cwAdd w w') (cwAdd v v') := by
  apply (rel_iff hk _ _).mpr
  intro G _ a b l d e H
  rw [ev_add,ev_add,(rel_iff hk _ _).mp h G a b l d e H,
    (rel_iff hk _ _).mp h' G a b l d e H]

theorem rel_smul {k r s : ℕ} (hk : 1 ≤ k) (m : ℤ) (w v : CharWeight)
    (h : CharEvalEq k r s w v) :
    CharEvalEq k r s (cwSmul m w) (cwSmul m v) := by
  apply (rel_iff hk _ _).mpr
  intro G _ a b l d e H
  rw [ev_smul,ev_smul,(rel_iff hk _ _).mp h G a b l d e H]


def p (w : CharWeight) : ℤ := w.1 - w.2.1 - w.2.2.2.1 + w.2.2.2.2
def q (k : ℕ) (w : CharWeight) : ℤ := (k : ℤ) * (w.2.1 - w.2.2.2.2) + w.2.2.1
def t (k : ℕ) (w : CharWeight) : ℤ := (k : ℤ) * (w.1 - w.2.2.2.1) + w.2.2.1

theorem ev_norm {G : Type} [AddCommGroup G] {k r s : ℕ} {a b l d e : G}
    (H : admiss k r s a b l d e) (w : CharWeight) :
    ev a b l d e w = p w • a + q k w • l := by
  obtain ⟨h1,h2,h3,_,_⟩ := H
  have hd : d = -a := eq_neg_of_add_eq_zero_right h1
  have he : e = -b := eq_neg_of_add_eq_zero_right h2
  have hb : b = (k : ℤ) • l - a := by
    rw [natCast_zsmul, ← h3]
    abel
  rw [hd,he,hb]
  unfold ev p q
  module

theorem ev_norm_left {G : Type} [AddCommGroup G] {k s : ℕ} {a b l d e : G}
    (H : admiss k 0 s a b l d e) (w : CharWeight) :
    ev a b l d e w = q k w • l := by
  have hd := H.2.2.2.1 rfl
  have ha : a = 0 := by simpa [hd] using H.1
  rw [ev_norm H,ha,smul_zero,zero_add]

theorem ev_norm_right {G : Type} [AddCommGroup G] {k r : ℕ} {a b l d e : G}
    (H : admiss k r 0 a b l d e) (w : CharWeight) :
    ev a b l d e w = t k w • l := by
  have he := H.2.2.2.2 rfl
  have hb : b = 0 := by simpa [he] using H.2.1
  have ha : a = (k : ℤ) • l := by
    simpa [hb, natCast_zsmul] using H.2.2.1
  have hd := eq_neg_of_add_eq_zero_right H.1
  rw [hd,ha,hb,he]
  unfold ev t
  module

theorem ev_norm_zero {G : Type} [AddCommGroup G] {k : ℕ} {a b l d e : G}
    (H : admiss k 0 0 a b l d e) (w : CharWeight) :
    ev a b l d e w = w.2.2.1 • l := by
  have hd := H.2.2.2.1 rfl
  have he := H.2.2.2.2 rfl
  have ha : a = 0 := by simpa [hd] using H.1
  have hb : b = 0 := by simpa [he] using H.2.1
  simp [ev,ha,hb,hd,he]

theorem rel_pair {k r s : ℕ} (hk : 1 ≤ k) (hr : 0 < r) (hs : 0 < s) (w v : CharWeight) :
    CharEvalEq k r s w v ↔ (p w, q k w) = (p v, q k v) := by
  rw [rel_iff hk]
  constructor
  · intro H
    have hA : admiss k r s ((1,0) : ℤ × ℤ) (-1,k) (0,1) (-1,0) (1,-(k : ℤ)) := by
      refine ⟨?_,?_,?_,?_,?_⟩ <;> simp [Prod.smul_mk]; all_goals omega
    have h := H (ℤ × ℤ) _ _ _ _ _ hA
    rw [ev_norm hA,ev_norm hA] at h
    simpa [Prod.smul_mk, zsmul_eq_mul] using h
  · intro h G _ a b l d e H
    have h1 : p w = p v := congrArg Prod.fst h
    have h2 : q k w = q k v := congrArg Prod.snd h
    rw [ev_norm H,ev_norm H,h1,h2]

theorem rel_left {k s : ℕ} (hk : 1 ≤ k) (hs : 0 < s) (w v : CharWeight) :
    CharEvalEq k 0 s w v ↔ q k w = q k v := by
  rw [rel_iff hk]
  constructor
  · intro H
    have hA : admiss k 0 s (0 : ℤ) k 1 0 (-(k : ℤ)) := by
      refine ⟨?_,?_,?_,?_,?_⟩ <;> simp; omega
    have h := H ℤ _ _ _ _ _ hA
    rw [ev_norm_left hA, ev_norm_left hA] at h
    simpa [zsmul_eq_mul] using h
  · intro h G _ a b l d e H
    rw [ev_norm_left H,ev_norm_left H,h]

theorem rel_right {k r : ℕ} (hk : 1 ≤ k) (hr : 0 < r) (w v : CharWeight) :
    CharEvalEq k r 0 w v ↔ t k w = t k v := by
  rw [rel_iff hk]
  constructor
  · intro H
    have hA : admiss k r 0 (k : ℤ) 0 1 (-(k : ℤ)) 0 := by
      refine ⟨?_,?_,?_,?_,?_⟩ <;> simp; omega
    have h := H ℤ _ _ _ _ _ hA
    rw [ev_norm_right hA, ev_norm_right hA] at h
    simpa [zsmul_eq_mul] using h
  · intro h G _ a b l d e H
    rw [ev_norm_right H,ev_norm_right H,h]

theorem rel_zero {k : ℕ} (hk : 1 ≤ k) (w v : CharWeight) :
    CharEvalEq k 0 0 w v ↔ (w.2.2.1 : ZMod k) = (v.2.2.1 : ZMod k) := by
  rw [rel_iff hk]
  constructor
  · intro H
    have hA : admiss k 0 0 (0 : ZMod k) 0 1 0 0 := by
      simp [admiss,nsmul_eq_mul]
    have h := H (ZMod k) _ _ _ _ _ hA
    rw [ev_norm_zero hA,ev_norm_zero hA] at h
    simpa [zsmul_eq_mul] using h
  · intro h G _ a b l d e H
    rw [ev_norm_zero H,ev_norm_zero H]
    have hd := H.2.2.2.1 rfl
    have he := H.2.2.2.2 rfl
    have ha : a = 0 := by simpa [hd] using H.1
    have hb : b = 0 := by simpa [he] using H.2.1
    have hkl : (k : ℤ) • l = 0 := by
      simpa [ha,hb,natCast_zsmul] using H.2.2.1.symm
    have hz : ((w.2.2.1 - v.2.2.1 : ℤ) : ZMod k) = 0 := by rw [Int.cast_sub,h,sub_self]
    obtain ⟨c,hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    have hh : (w.2.2.1 - v.2.2.1) • l = 0 := by
      rw [hc,mul_comm,mul_zsmul,hkl,smul_zero]
    rw [sub_zsmul] at hh
    exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using hh)


def ca {k r s : ℕ} (hk : 1 ≤ k) (x y : CharGroup k r s) : CharGroup k r s :=
  Quot.liftOn x
    (fun w => Quot.liftOn y (fun v => chiOf (cwAdd w v)) (by
      intro a b h
      apply Quot.sound
      exact rel_add hk _ _ _ _ (fun _ _ _ _ _ _ _ _ _ _ _ => rfl) h))
    (by
      intro a b h
      induction y using Quot.ind with
      | mk v =>
        apply Quot.sound
        exact rel_add hk _ _ _ _ h (fun _ _ _ _ _ _ _ _ _ _ _ => rfl))

def cs {k r s : ℕ} (hk : 1 ≤ k) (m : ℤ) (x : CharGroup k r s) : CharGroup k r s :=
  Quot.liftOn x (fun w => chiOf (cwSmul m w))
    (fun a b h => Quot.sound (rel_smul hk m a b h))

noncomputable def ce {k r s : ℕ} {T : Type} (f : CharWeight → T)
    (H : ∀ w v, CharEvalEq k r s w v ↔ f w = f v)
    (hs : Function.Surjective f) : CharGroup k r s ≃ T :=
  Equiv.ofBijective (Quot.lift f (fun w v h => (H w v).mp h)) (by
    constructor
    · intro x y
      induction x using Quot.ind with
      | mk w =>
        induction y using Quot.ind with
        | mk v =>
          intro h
          exact Quot.sound ((H w v).mpr h)
    · intro z
      obtain ⟨w, hw⟩ := hs z
      exact ⟨chiOf w, hw⟩)

theorem ce_add {k r s : ℕ} (hk : 1 ≤ k) {T : Type} [Add T] (f : CharWeight → T)
    (H : ∀ w v, CharEvalEq k r s w v ↔ f w = f v)
    (hs : Function.Surjective f)
    (hadd : ∀ w v, f (cwAdd w v) = f w + f v) (x y : CharGroup k r s) :
    ce f H hs (ca hk x y) = ce f H hs x + ce f H hs y := by
  induction x using Quot.ind with
  | mk w =>
    induction y using Quot.ind with
    | mk v =>
      exact hadd w v

theorem c_rel {k r s : ℕ} (hk : 1 ≤ k) :
    ca hk (chiDA (k := k) (r := r) (s := s)) chiDD = chiZero ∧
    ca hk (chiDA' (k := k) (r := r) (s := s)) chiDD' = chiZero ∧
    ca hk (chiDA (k := k) (r := r) (s := s)) chiDA' = cs hk (k : ℤ) chiLam := by
  refine ⟨?_,?_,?_⟩ <;> apply Quot.sound <;> apply (rel_iff hk _ _).mpr
  all_goals intro G _ a b l d e H
  · simpa [ev,cwAdd,cwDA,cwDD,cwZero] using H.1
  · simpa [ev,cwAdd,cwDA',cwDD',cwZero] using H.2.1
  · simpa [ev,cwAdd,cwSmul,cwDA,cwDA',cwLam] using H.2.2.1

theorem pair_case {k r s : ℕ} (hk : 1 ≤ k) (hr : 0 < r) (hs : 0 < s) :
    ∃ e : CharGroup k r s ≃ ℤ × ℤ,
      (∀ x y, e (ca hk x y) = ((e x).1 + (e y).1, (e x).2 + (e y).2)) ∧
      e chiDA = (1,0) ∧ e chiLam = (0,1) := by
  let f (w : CharWeight) := (p w, q k w)
  have H := rel_pair hk hr hs
  have hsurj : Function.Surjective f := by
    rintro ⟨a,b⟩
    exact ⟨(a,0,b,0,0), by simp [f,p,q]⟩
  refine ⟨ce f H hsurj, ?_, ?_, ?_⟩
  · apply ce_add hk f H hsurj
    intro w v
    apply Prod.ext <;> dsimp [f,p,q,cwAdd] <;> ring
  · change f cwDA = _
    simp [f,p,q,cwDA]
  · change f cwLam = _
    simp [f,p,q,cwLam]

theorem left_case {k s : ℕ} (hk : 1 ≤ k) (hs : 0 < s) :
    chiDD (k := k) (r := 0) (s := s) = chiZero ∧
    chiDA (k := k) (r := 0) (s := s) = chiZero ∧
    ∃ e : CharGroup k 0 s ≃ ℤ,
      (∀ x y, e (ca hk x y) = e x + e y) ∧ e chiLam = 1 := by
  have H := rel_left hk hs
  have hsurj : Function.Surjective (q k) := by
    intro b
    exact ⟨(0,0,b,0,0), by simp [q]⟩
  refine ⟨?_,?_,ce (q k) H hsurj,?_,?_⟩
  · apply Quot.sound
    exact (H _ _).mpr (by simp [q,cwDD,cwZero])
  · apply Quot.sound
    exact (H _ _).mpr (by simp [q,cwDA,cwZero])
  · apply ce_add hk _ H hsurj
    intro w v
    dsimp [q,cwAdd]
    ring
  · change q k cwLam = 1
    simp [q,cwLam]

theorem right_case {k r : ℕ} (hk : 1 ≤ k) (hr : 0 < r) :
    chiDD' (k := k) (r := r) (s := 0) = chiZero ∧
    chiDA' (k := k) (r := r) (s := 0) = chiZero ∧
    ∃ e : CharGroup k r 0 ≃ ℤ,
      (∀ x y, e (ca hk x y) = e x + e y) ∧ e chiLam = 1 := by
  have H := rel_right hk hr
  have hsurj : Function.Surjective (t k) := by
    intro b
    exact ⟨(0,0,b,0,0), by simp [t]⟩
  refine ⟨?_,?_,ce (t k) H hsurj,?_,?_⟩
  · apply Quot.sound
    exact (H _ _).mpr (by simp [t,cwDD',cwZero])
  · apply Quot.sound
    exact (H _ _).mpr (by simp [t,cwDA',cwZero])
  · apply ce_add hk _ H hsurj
    intro w v
    dsimp [t,cwAdd]
    ring
  · change t k cwLam = 1
    simp [t,cwLam]


theorem zero_case {k : ℕ} (hk : 1 ≤ k) :
    chiDD (k := k) (r := 0) (s := 0) = chiZero ∧
    chiDD' (k := k) (r := 0) (s := 0) = chiZero ∧
    chiDA (k := k) (r := 0) (s := 0) = chiZero ∧
    chiDA' (k := k) (r := 0) (s := 0) = chiZero ∧
    cs hk (k : ℤ) (chiLam (k := k) (r := 0) (s := 0)) = chiZero ∧
    (2 ≤ k → chiLam (k := k) (r := 0) (s := 0) ≠ chiZero) ∧
    ∃ e : CharGroup k 0 0 ≃ Fin k,
      (∀ x y, e (ca hk x y) = finModAdd (e x) (e y)) ∧
      e chiLam = ⟨1 % k, Nat.mod_lt 1 (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)⟩ := by
  let f (w : CharWeight) : ZMod k := w.2.2.1
  have H := rel_zero hk
  have hsurj : Function.Surjective f := by
    intro z
    obtain ⟨i,hi⟩ := ZMod.intCast_surjective z
    exact ⟨(0,0,i,0,0),hi⟩
  let E := ce f H hsurj
  have hmap (x y : CharGroup k 0 0) : E (ca hk x y) = E x + E y := by
    apply ce_add hk f H hsurj
    intro w v
    exact Int.cast_add _ _
  have hE0 : E chiZero = 0 := by change f cwZero = 0; simp [f,cwZero]
  have hE1 : E chiLam = 1 := by change f cwLam = 1; simp [f,cwLam]
  let instNZ : NeZero k := ⟨by omega⟩
  refine ⟨?_,?_,?_,?_,?_,?_, E.trans (ZMod.finEquiv k).symm,?_,?_⟩
  · apply Quot.sound
    exact (H _ _).mpr (by rfl)
  · apply Quot.sound
    exact (H _ _).mpr (by rfl)
  · apply Quot.sound
    exact (H _ _).mpr (by rfl)
  · apply Quot.sound
    exact (H _ _).mpr (by rfl)
  · apply Quot.sound
    apply (H _ _).mpr
    simp [cwSmul,cwLam,cwZero]
  · intro h2 he
    have instNT : Nontrivial (ZMod k) := ZMod.nontrivial_iff.mpr (by omega)
    have he' := congrArg E he
    rw [hE1,hE0] at he'
    exact one_ne_zero he'
  · intro x y
    change (ZMod.finEquiv k).symm (E (ca hk x y)) =
      finModAdd ((ZMod.finEquiv k).symm (E x)) ((ZMod.finEquiv k).symm (E y))
    rw [hmap,map_add]
    rfl
  · change (ZMod.finEquiv k).symm (E chiLam) = _
    rw [hE1,map_one]
    apply Fin.ext
    change ((1 : Fin k).val) = 1 % k
    exact Fin.val_natCast 1 k

end OMA.Aux_mo_381450

theorem OMA.solution : type_of% @OMA.S_mo_381450.main := by
  open OMA.Aux_mo_381450 in
  intro k r s hk
  refine ⟨?_,?_⟩
  · intro R _
    exact ⟨blocks, detrel, hits hk⟩
  · obtain ⟨h1,h2,h3⟩ := c_rel (r := r) (s := s) hk
    refine ⟨ca hk, cs hk, fun _ _ => rfl, fun _ _ => rfl, h1,h2,h3,?_,?_,?_,?_⟩
    · exact pair_case hk
    · rintro rfl hs
      exact left_case hk hs
    · rintro hr rfl
      exact right_case hk hr
    · rintro rfl rfl
      exact zero_case hk
