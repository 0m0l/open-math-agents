import OMAStatements.S_mo_296491
import Mathlib

namespace OMA_H_S
open TensorProduct

def IsQ {A B : Type} [AddCommGroup A] [AddCommGroup B] (q : A → B) : Prop :=
  (∀ a : A, q (-a) = q a) ∧
  (∀ a₁ a₂ b : A,
    q (a₁ + a₂ + b) - q (a₁ + a₂) - q b =
      (q (a₁ + b) - q a₁ - q b) + (q (a₂ + b) - q a₂ - q b))

def UP {A G : Type} [AddCommGroup A] [AddCommGroup G] (γ : A → G) : Prop :=
  ∀ (B : Type) [AddCommGroup B] (q : A → B),
    (∀ a : A, q (-a) = q a) →
    (∀ a₁ a₂ b : A,
      q (a₁ + a₂ + b) - q (a₁ + a₂) - q b =
        (q (a₁ + b) - q a₁ - q b) + (q (a₂ + b) - q a₂ - q b)) →
    ∃! f : G →+ B, ∀ a : A, f (γ a) = q a

def br {A B : Type} [AddCommGroup A] [AddCommGroup B] (q : A → B) (h : IsQ q) (y : A) : A →+ B :=
  AddMonoidHom.mk' (fun x => q (x + y) - q x - q y) (fun a b => h.2 a b y)

lemma q0 {A B : Type} [AddCommGroup A] [AddCommGroup B] (q : A → B) (h : IsQ q) : q 0 = 0 := by
  have := (br q h 0).map_zero
  simpa [br] using this

lemma qdiag {A B : Type} [AddCommGroup A] [AddCommGroup B] (q : A → B) (h : IsQ q) (a : A) :
    q (a + a) - q a - q a = (2 : ℤ) • q a := by
  have h1 := (br q h a).map_neg a
  simp only [br, AddMonoidHom.mk'_apply, neg_add_cancel, q0 q h, h.1] at h1
  rw [two_zsmul]
  have := congrArg Neg.neg h1
  rw [neg_neg] at this
  rw [← this]; abel

lemma qsmul {A B : Type} [AddCommGroup A] [AddCommGroup B] (q : A → B) (h : IsQ q) (n : ℤ) (a : A) :
    q (n • a) = (n * n) • q a := by
  have key : ∀ n : ℤ, q ((n + 1) • a) = q (n • a) + q a + (2 * n) • q a := by
    intro n
    have h1 := map_zsmul (br q h a) n a
    simp only [br, AddMonoidHom.mk'_apply] at h1
    rw [qdiag q h a, smul_smul, mul_comm] at h1
    rw [add_smul, one_smul, ← h1]; abel
  have nat : ∀ m : ℕ, q ((m : ℤ) • a) = ((m : ℤ) * m) • q a := by
    intro m
    induction m with
    | zero => simp [q0 q h]
    | succ k ih =>
      push_cast
      rw [key, ih]
      have : ((k:ℤ)+1) * ((k:ℤ)+1) = (k:ℤ)*k + 1 + 2 * k := by ring
      rw [this, add_smul, add_smul, one_smul]
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · exact nat m
  · rw [neg_smul, h.1, nat, neg_mul_neg]

lemma comp_isQ {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] (q : A → B)
    (h : IsQ q) (f : B →+ C) : IsQ (fun a => f (q a)) := by
  refine ⟨fun a => by simp only [h.1], fun a b c => ?_⟩
  simp only [← map_sub, ← map_add, h.2]

lemma ext' {A G B : Type} [AddCommGroup A] [AddCommGroup G] [AddCommGroup B] (γ : A → G)
    (h : IsQ γ) (u : UP γ) (f g : G →+ B) (e : ∀ a, f (γ a) = g (γ a)) : f = g := by
  have c := comp_isQ γ h g
  exact (u B _ c.1 c.2).unique e (fun _ => rfl)

lemma exist (A : Type) [AddCommGroup A] :
    ∃ (G : Type) (_ : AddCommGroup G) (γ : A → G), IsQ γ ∧ UP γ := by
  let S : Set (A →₀ ℤ) :=
    {x | (∃ a : A, x = Finsupp.single (-a) 1 - Finsupp.single a 1) ∨
      ∃ a₁ a₂ b : A, x =
        (Finsupp.single (a₁ + a₂ + b) 1 - Finsupp.single (a₁ + a₂) 1 - Finsupp.single b 1) -
          ((Finsupp.single (a₁ + b) 1 - Finsupp.single a₁ 1 - Finsupp.single b 1) +
            (Finsupp.single (a₂ + b) 1 - Finsupp.single a₂ 1 - Finsupp.single b 1))}
  let N := AddSubgroup.closure S
  let γ : A → (A →₀ ℤ) ⧸ N := fun a => QuotientAddGroup.mk' N (Finsupp.single a 1)
  have hz : ∀ x ∈ S, QuotientAddGroup.mk' N x = 0 := fun x hx =>
    (QuotientAddGroup.eq_zero_iff x).2 (AddSubgroup.subset_closure hx)
  refine ⟨(A →₀ ℤ) ⧸ N, inferInstance, γ, ⟨?_, ?_⟩, ?_⟩
  · intro a
    have := hz _ (Or.inl ⟨a, rfl⟩)
    rwa [map_sub, sub_eq_zero] at this
  · intro a b c
    have := hz _ (Or.inr ⟨a, b, c, rfl⟩)
    simp only [map_sub, map_add (QuotientAddGroup.mk' N)] at this
    rwa [sub_eq_zero] at this
  · intro B _ q h1 h2
    let F : (A →₀ ℤ) →+ B := Finsupp.liftAddHom (fun a => zmultiplesHom B (q a))
    have hF : ∀ a, F (Finsupp.single a 1) = q a := fun a => by simp [F]
    have hN : N ≤ F.ker := by
      refine (AddSubgroup.closure_le _).2 ?_
      rintro x (⟨a, rfl⟩ | ⟨a, b, c, rfl⟩)
      · simp [hF, h1]
      · simp [hF, h2]
    refine ⟨QuotientAddGroup.lift N F hN, fun a => hF a, fun g hg => ?_⟩
    apply QuotientAddGroup.addMonoidHom_ext
    apply Finsupp.addHom_ext'
    intro a
    apply AddMonoidHom.ext_int
    exact (hg a).trans (hF a).symm

end OMA_H_S

open OMA_H_S TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_296491.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A _
    constructor
    · obtain ⟨G, i, γ, h, u⟩ := exist A
      exact ⟨G, i, γ, h.1, h.2, u⟩
    · intro G₁ G₂ _ _ γ₁ γ₂ ⟨a1, a2, u1⟩ ⟨b1, b2, u2⟩
      have h1 : IsQ γ₁ := ⟨a1, a2⟩
      have h2 : IsQ γ₂ := ⟨b1, b2⟩
      obtain ⟨f, hf, _⟩ := u1 G₂ γ₂ b1 b2
      obtain ⟨g, hg, _⟩ := u2 G₁ γ₁ a1 a2
      have gf : g.comp f = AddMonoidHom.id G₁ := ext' γ₁ h1 u1 _ _ (fun a => by simp [hf, hg])
      have fg : f.comp g = AddMonoidHom.id G₂ := ext' γ₂ h2 u2 _ _ (fun a => by simp [hf, hg])
      let e : G₁ ≃+ G₂ :=
        { toFun := f, invFun := g
          left_inv := fun x => DFunLike.congr_fun gf x
          right_inv := fun x => DFunLike.congr_fun fg x
          map_add' := f.map_add }
      refine ⟨e, hf, fun e' he' => ?_⟩
      have : (e' : G₁ →+ G₂) = f := ext' γ₁ h1 u1 _ _ (fun a => (he' a).trans (hf a).symm)
      ext x
      exact DFunLike.congr_fun this x
  · intro A B _ _ q a1 a2
    have h : IsQ q := ⟨a1, a2⟩
    exact ⟨q0 q h, qdiag q h, qsmul q h⟩
  · intro A G _ _ γ a1 a2 u
    have h : IsQ γ := ⟨a1, a2⟩
    obtain ⟨s, hs, _⟩ := u (A ⊗[ℤ] A) (fun a => a ⊗ₜ[ℤ] a)
      (fun a => by simp [neg_tmul, tmul_neg])
      (fun a b c => by simp only [add_tmul, tmul_add]; abel)
    let β : A →+ A →+ G := AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (fun b => γ (a + b) - γ a - γ b)
        (fun b c => by
          have := h.2 b c a
          simp only [add_comm _ a] at this
          rw [sub_right_comm, this]; abel))
      (fun a b => by
        ext c
        exact h.2 a b c)
    let w : A ⊗[ℤ] A →+ G := liftAddHom β (fun r a b => by simp [map_zsmul])
    have hw : ∀ a b : A, w (a ⊗ₜ[ℤ] b) = γ (a + b) - γ a - γ b := fun a b => rfl
    refine ⟨s, w, hs, hw, ?_, ?_⟩
    · have : w.comp s = (2 : ℤ) • AddMonoidHom.id G := ext' γ h u _ _ (fun a => by
        simp only [AddMonoidHom.comp_apply, hs, hw, AddMonoidHom.smul_apply, AddMonoidHom.id_apply]
        exact qdiag γ h a)
      intro g
      exact DFunLike.congr_fun this g
    · intro a b
      rw [hw, map_sub, map_sub, hs, hs, hs]
      simp only [add_tmul, tmul_add]; abel
  · intro A B GA GB GAB _ _ _ _ _ γA γB γAB a1 a2 uA b1 b2 uB c1 c2 uC
    have hA : IsQ γA := ⟨a1, a2⟩
    have hB : IsQ γB := ⟨b1, b2⟩
    have hC : IsQ γAB := ⟨c1, c2⟩
    obtain ⟨f, hf, _⟩ := uC (GA × GB × (A ⊗[ℤ] B)) (fun p => (γA p.1, γB p.2, p.1 ⊗ₜ[ℤ] p.2))
      (fun p => by simp [a1, b1, neg_tmul, tmul_neg])
      (fun p r s => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · exact a2 _ _ _
        · exact b2 _ _ _
        · simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, add_tmul, tmul_add]; abel)
    obtain ⟨iA, hiA, _⟩ := uA GAB (fun a => γAB (a, 0))
      (fun a => by
        have := c1 (a, 0)
        simpa using this)
      (fun x y z => by
        have := c2 (x, 0) (y, 0) (z, 0)
        simpa using this)
    obtain ⟨iB, hiB, _⟩ := uB GAB (fun b => γAB (0, b))
      (fun a => by
        have := c1 (0, a)
        simpa using this)
      (fun x y z => by
        have := c2 (0, x) (0, y) (0, z)
        simpa using this)
    let β : A →+ B →+ GAB := AddMonoidHom.mk' (fun a => AddMonoidHom.mk'
        (fun b => γAB (a, b) - γAB (a, 0) - γAB (0, b))
        (fun b c => by
          have := c2 (0, b) (0, c) (a, 0)
          simp only [Prod.mk_add_mk, add_zero, zero_add] at this
          rw [sub_right_comm, this]; abel))
      (fun a b => by
        ext c
        have := c2 (a, 0) (b, 0) (0, c)
        simp only [Prod.mk_add_mk, add_zero, zero_add] at this
        exact this)
    let t : A ⊗[ℤ] B →+ GAB := liftAddHom β (fun r a b => by simp [map_zsmul])
    have ht : ∀ a b, t (a ⊗ₜ[ℤ] b) = γAB (a, b) - γAB (a, 0) - γAB (0, b) := fun a b => rfl
    let g : GA × GB × (A ⊗[ℤ] B) →+ GAB := iA.coprod (iB.coprod t)
    have gf : g.comp f = AddMonoidHom.id GAB := ext' γAB hC uC _ _ (fun p => by
      obtain ⟨a, b⟩ := p
      simp only [AddMonoidHom.comp_apply, hf, g, AddMonoidHom.coprod_apply, hiA, hiB, ht,
        AddMonoidHom.id_apply]
      abel)
    have f1 : f.comp iA = AddMonoidHom.inl GA (GB × (A ⊗[ℤ] B)) := ext' γA hA uA _ _ (fun a => by
      simp [hiA, hf, q0 γB hB])
    have f2 : f.comp iB = (AddMonoidHom.inr GA (GB × (A ⊗[ℤ] B))).comp (AddMonoidHom.inl _ _) :=
      ext' γB hB uB _ _ (fun a => by simp [hiB, hf, q0 γA hA])
    have f3 : ∀ x, f (t x) = (0, 0, x) := by
      intro x
      induction x using TensorProduct.induction_on with
      | zero => simp [Prod.ext_iff]
      | tmul a b => simp [ht, hf, q0 γA hA, q0 γB hB]
      | add x y hx hy => simp [hx, hy]
    have fg : ∀ x, f (g x) = x := by
      rintro ⟨x, y, z⟩
      have e1 := DFunLike.congr_fun f1 x
      have e2 := DFunLike.congr_fun f2 y
      simp only [AddMonoidHom.comp_apply] at e1 e2
      simp only [g, AddMonoidHom.coprod_apply, map_add, e1, e2, f3]
      simp
    refine ⟨{ toFun := f, invFun := g, left_inv := fun x => DFunLike.congr_fun gf x,
              right_inv := fg, map_add' := f.map_add }, fun a b => hf (a, b)⟩
  · intro G _ γ a1 a2 u
    have h : IsQ γ := ⟨a1, a2⟩
    obtain ⟨f, hf, _⟩ := u ℤ (fun n => n * n) (fun a => by ring) (fun a b c => by ring)
    let g : ℤ →+ G := zmultiplesHom G (γ 1)
    have gf : g.comp f = AddMonoidHom.id G := ext' γ h u _ _ (fun n => by
      have := qsmul γ h n 1
      rw [smul_eq_mul, mul_one] at this
      simp [g, hf, this])
    refine ⟨{ toFun := f, invFun := g, left_inv := fun x => DFunLike.congr_fun gf x,
              right_inv := fun n => by simp [g, map_zsmul, hf], map_add' := f.map_add }, hf⟩
  · intro G _ γ a1 a2 u
    have h : IsQ γ := ⟨a1, a2⟩
    obtain ⟨f, hf, _⟩ := u (ZMod 4) (fun a => if a = 0 then 0 else 1) (by decide) (by decide)
    have h4 : (4 : ℤ) • γ 1 = 0 := by
      have := qsmul γ h 2 1
      have e : (2 : ℤ) • (1 : ZMod 2) = 0 := by decide
      rw [e, q0 γ h] at this
      exact this.symm
    let g : ZMod 4 →+ G := ZMod.lift 4 ⟨zmultiplesHom G (γ 1), by simpa using h4⟩
    have g1 : g 1 = γ 1 := by
      have : g ((1 : ℤ) : ZMod 4) = (1 : ℤ) • γ 1 := by
        simp only [g, ZMod.lift_coe, zmultiplesHom_apply]
      simpa using this
    have z2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    have f0 : f (γ 0) = 0 := by simp [hf]
    have f1 : f (γ 1) = 1 := by rw [hf]; exact if_neg (by decide)
    have gf : g.comp f = AddMonoidHom.id G := ext' γ h u _ _ (fun a => by
      rcases z2 a with rfl | rfl
      · simp [q0 γ h]
      · simp [f1, g1])
    have fg : f.comp g = AddMonoidHom.id (ZMod 4) := by
      have key : (f.comp g) 1 = 1 := by simp [g1, f1]
      refine AddMonoidHom.ext (fun x => ?_)
      obtain ⟨n, rfl⟩ := ZMod.intCast_surjective x
      have e : (n : ZMod 4) = n • (1 : ZMod 4) := by simp
      rw [e, map_zsmul, map_zsmul, key, AddMonoidHom.id_apply]
    let E : G ≃+ ZMod 4 :=
      { toFun := f
        invFun := g
        left_inv := fun x => DFunLike.congr_fun gf x
        right_inv := fun x => DFunLike.congr_fun fg x
        map_add' := f.map_add }
    refine ⟨⟨E, f0, f1⟩, ?_⟩
    intro s hs inj
    have : s ((2 : ℤ) • γ 1) = s 0 := by
      rw [map_zsmul, map_zero, hs, smul_tmul']
      have e : (2 : ℤ) • (1 : ZMod 2) = 0 := by decide
      rw [e, zero_tmul]
    have := congrArg f (inj this)
    rw [map_zsmul, f1, map_zero] at this
    exact absurd this (by decide)
