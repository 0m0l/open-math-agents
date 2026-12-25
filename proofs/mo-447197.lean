import OMAStatements.S_mo_447197
import Mathlib

namespace OMA_H_S
open OMA.S_mo_447197

lemma mk_zero_iff {I : Type} (F : CechData I) (z : Z1 F) :
    @Eq (H1 F) (QuotientAddGroup.mk' (B1 F) z) 0 ↔ ∃ a : C0All F, d0 F a = z.1 :=
  QuotientAddGroup.eq_zero_iff z

lemma mk_surj {I : Type} (F : CechData I) (x : H1 F) : ∃ z : Z1 F, QuotientAddGroup.mk' (B1 F) z = x :=
  QuotientAddGroup.mk'_surjective (B1 F) x

lemma map_mk {I : Type} {F G : CechData I} (f : CechHom F G) (z : Z1 F) :
    mapH1 f (QuotientAddGroup.mk' (B1 F) z) = QuotientAddGroup.mk' (B1 G) (mapZ1 f z) := rfl

theorem part1 {I : Type} {A B C : CechData I} (S : CechSES A B C) : (∀ x : H1 A, mapH1 S.ι x = 0 ↔ ∃ c : Z0 C, ∃ b : C0All B, (∀ i, S.π.m0 i (b i) = c.1 i) ∧ ∃ z : Z1 A, x = QuotientAddGroup.mk' (B1 A) z ∧ ∀ i j, S.ι.m1 i j (z.1 i j) = d0 B b i j) ∧ (∀ y : H1 B, mapH1 S.π y = 0 ↔ ∃ x : H1 A, mapH1 S.ι x = y) ∧ ((∀ z : Z1 C, ∃ a : C0All C, d0 C a = z.1) → ∀ y : H1 B, ∃ x : H1 A, mapH1 S.ι x = y) ∧ ((∀ z : Z1 C, ∃ a : C0All C, d0 C a = z.1) → (∀ z : Z1 A, ∃ c : Z0 C, ∃ b : C0All B, (∀ i, S.π.m0 i (b i) = c.1 i) ∧ ∀ i j, S.ι.m1 i j (z.1 i j) = d0 B b i j) → ∀ y : H1 B, y = 0) := by
  have πι : ∀ i j a, S.π.m1 i j (S.ι.m1 i j a) = 0 := fun i j a => (S.ex1 i j _).2 ⟨a, rfl⟩
  have πd : ∀ (b : C0All B) i j, S.π.m1 i j (d0 B b i j) = d0 C (fun l => S.π.m0 l (b l)) i j := by
    intro b i j
    change S.π.m1 i j (B.r11 i j (b j) - B.r10 i j (b i)) = C.r11 i j (S.π.m0 j (b j)) - C.r10 i j (S.π.m0 i (b i))
    rw [map_sub, S.π.comm11, S.π.comm10]
  have p1 : ∀ x : H1 A, mapH1 S.ι x = 0 ↔ ∃ c : Z0 C, ∃ b : C0All B, (∀ i, S.π.m0 i (b i) = c.1 i) ∧ ∃ z : Z1 A, x = QuotientAddGroup.mk' (B1 A) z ∧ ∀ i j, S.ι.m1 i j (z.1 i j) = d0 B b i j := by
    intro x
    constructor
    · intro h
      obtain ⟨z, rfl⟩ := mk_surj A x
      rw [map_mk, mk_zero_iff] at h
      obtain ⟨b, hb⟩ := h
      have hb' : ∀ i j, S.ι.m1 i j (z.1 i j) = d0 B b i j := fun i j => (congrFun (congrFun hb i) j).symm
      have hc : d0 C (fun l => S.π.m0 l (b l)) = 0 := by
        funext i j
        rw [← πd, ← hb', πι]
        rfl
      exact ⟨⟨_, hc⟩, b, fun _ => rfl, z, rfl, hb'⟩
    · rintro ⟨c, b, _, z, rfl, h⟩
      rw [map_mk, mk_zero_iff]
      exact ⟨b, funext fun i => funext fun j => (h i j).symm⟩
  have p2 : ∀ y : H1 B, mapH1 S.π y = 0 ↔ ∃ x : H1 A, mapH1 S.ι x = y := by
    intro y
    constructor
    · intro h
      obtain ⟨w, rfl⟩ := mk_surj B y
      rw [map_mk, mk_zero_iff] at h
      obtain ⟨c, hc⟩ := h
      choose b hb using fun i => S.π0_surj i (c i)
      have hb' : (fun l => S.π.m0 l (b l)) = c := funext hb
      have : ∀ i j, ∃ a, S.ι.m1 i j a = w.1 i j - d0 B b i j := by
        intro i j
        apply (S.ex1 i j _).1
        rw [map_sub]
        erw [πd, hb']
        have := congrFun (congrFun hc i) j
        rw [this]
        exact sub_self _
      choose z hz using this
      have hz1 : d1 A z = 0 := by
        funext i j k
        apply S.ι2_inj i j k
        have hw : d1 B (w.1 - d0 B b) = 0 := by
          have hdd : d1 B (d0 B b) = 0 := by
            funext i j k
            exact B.dd0 i j k b
          rw [map_sub, hdd, sub_zero]
          exact w.2
        have hw' := congrFun (congrFun (congrFun hw i) j) k
        change S.ι.m2 i j k (A.r20 i j k (z j k) - A.r21 i j k (z i k) + A.r22 i j k (z i j)) = S.ι.m2 i j k 0
        rw [map_zero, map_add, map_sub, S.ι.comm20, S.ι.comm21, S.ι.comm22, hz, hz, hz]
        exact hw'
      refine ⟨QuotientAddGroup.mk' (B1 A) ⟨z, hz1⟩, ?_⟩
      rw [map_mk]
      apply (QuotientAddGroup.eq).2
      refine ⟨b, ?_⟩
      funext i j
      change d0 B b i j = -(S.ι.m1 i j (z i j)) + w.1 i j
      rw [hz]; abel
    · rintro ⟨x, rfl⟩
      obtain ⟨z, rfl⟩ := mk_surj A x
      rw [map_mk, map_mk, mk_zero_iff]
      refine ⟨0, ?_⟩
      rw [map_zero]
      funext i j
      exact (πι i j _).symm
  have p3 : (∀ z : Z1 C, ∃ a : C0All C, d0 C a = z.1) → ∀ y : H1 B, ∃ x : H1 A, mapH1 S.ι x = y := by
    intro h y
    apply (p2 y).1
    obtain ⟨w, hw⟩ := mk_surj C (mapH1 S.π y)
    rw [← hw, mk_zero_iff]
    exact h w
  refine ⟨p1, p2, p3, ?_⟩
  intro h h' y
  obtain ⟨x, rfl⟩ := p3 h y
  obtain ⟨z, rfl⟩ := mk_surj A x
  obtain ⟨c, b, hc, hb⟩ := h' z
  exact (p1 _).2 ⟨c, b, hc, z, rfl, hb⟩

def φ : Z1 triCoverS1 →+ ℤ where
  toFun z := (show ℤ from z.1 0 1) + (show ℤ from z.1 1 2) - (show ℤ from z.1 0 2)
  map_zero' := rfl
  map_add' a b := by
    change ((show ℤ from a.1 0 1) + (show ℤ from b.1 0 1)) + ((show ℤ from a.1 1 2) + (show ℤ from b.1 1 2))
      - ((show ℤ from a.1 0 2) + (show ℤ from b.1 0 2)) = _
    ring

lemma coc (z : Z1 triCoverS1) (i j k : Fin 3) (h : i = j ∨ j = k ∨ i = k) :
    (show ℤ from z.1 j k) - (show ℤ from z.1 i k) + (show ℤ from z.1 i j) = 0 :=
  congrFun (congrFun (congrFun (congrFun z.2 i) j) k) ⟨h⟩

lemma h1iso : Nonempty (H1 triCoverS1 ≃+ ℤ) := by
  have hs : Function.Surjective φ := by
    intro n
    let w : Fin 3 → Fin 3 → ℤ := fun i j => if i = 0 ∧ j = 1 then n else if i = 1 ∧ j = 0 then -n else 0
    have hw : d1 triCoverS1 w = 0 := by
      funext i j k ⟨h⟩
      change w j k - w i k + w i j = 0
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [w] at h ⊢
    refine ⟨⟨w, hw⟩, ?_⟩
    change w 0 1 + w 1 2 - w 0 2 = n
    simp [w]
  have hk : B1 triCoverS1 = φ.ker := by
    ext z
    constructor
    · rintro ⟨a, ha⟩
      have h : ∀ i j : Fin 3, (show ℤ from z.1 i j) = (show ℤ from a j) - (show ℤ from a i) :=
        fun i j => (congrFun (congrFun ha i) j).symm
      change (show ℤ from z.1 0 1) + (show ℤ from z.1 1 2) - (show ℤ from z.1 0 2) = 0
      rw [h, h, h]; ring
    · intro hz
      change (show ℤ from z.1 0 1) + (show ℤ from z.1 1 2) - (show ℤ from z.1 0 2) = 0 at hz
      let a : Fin 3 → ℤ := fun i => show ℤ from z.1 0 i
      refine ⟨a, ?_⟩
      funext i j
      change a j - a i = (show ℤ from z.1 i j)
      obtain ⟨g, hg⟩ : ∃ g : Fin 3 → Fin 3 → ℤ, ∀ i j, (show ℤ from z.1 i j) = g i j :=
        ⟨fun i j => z.1 i j, fun _ _ => rfl⟩
      have d : ∀ i : Fin 3, g i i = 0 := by
        intro i
        have := coc z i i i (Or.inl rfl)
        simp only [hg] at this
        omega
      have s : ∀ i j : Fin 3, g j i = -(g i j) := by
        intro i j
        have := coc z i j i (Or.inr (Or.inr rfl))
        simp only [hg] at this
        have := d i
        omega
      have d0' := d 0
      have d1' := d 1
      have d2' := d 2
      have s1 := s 0 1
      have s2 := s 0 2
      have s3 := s 1 2
      change (show ℤ from z.1 0 1) + (show ℤ from z.1 1 2) - (show ℤ from z.1 0 2) = 0 at hz
      simp only [a, hg] at hz ⊢
      fin_cases i <;> fin_cases j <;> simp <;> omega
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hk).trans (QuotientAddGroup.quotientKerEquivOfSurjective φ hs)⟩

def S3 : CechSES triCoverS1 triCoverS1 (zeroData (Fin 3)) where
  ι := { m0 := fun _ => AddMonoidHom.id _, m1 := fun _ _ => AddMonoidHom.id _, m2 := fun _ _ _ => AddMonoidHom.id _,
         comm10 := fun _ _ _ => rfl, comm11 := fun _ _ _ => rfl, comm20 := fun _ _ _ _ => rfl,
         comm21 := fun _ _ _ _ => rfl, comm22 := fun _ _ _ _ => rfl }
  π := { m0 := fun _ => 0, m1 := fun _ _ => 0, m2 := fun _ _ _ => 0,
         comm10 := fun _ _ _ => rfl, comm11 := fun _ _ _ => rfl, comm20 := fun _ _ _ _ => rfl,
         comm21 := fun _ _ _ _ => rfl, comm22 := fun _ _ _ _ => rfl }
  ι0_inj _ := fun _ _ h => h
  ι1_inj _ _ := fun _ _ h => h
  ι2_inj _ _ _ := fun _ _ h => h
  π0_surj _ := fun _ => ⟨0, rfl⟩
  π1_surj _ _ := fun _ => ⟨0, rfl⟩
  ex0 _ y := ⟨fun _ => ⟨y, rfl⟩, fun _ => rfl⟩
  ex1 _ _ y := ⟨fun _ => ⟨y, rfl⟩, fun _ => rfl⟩
  ex2 _ _ _ y := ⟨fun _ => ⟨y, rfl⟩, fun _ => rfl⟩

end OMA_H_S

open OMA_H_S OMA.S_mo_447197 in
theorem OMA.solution : type_of% @OMA.S_mo_447197.main := by
  refine ⟨fun S => part1 S, ?_, ?_, ?_⟩
  · intro I P U G _ cov
    choose i0 h0 using cov
    have h1 : ∀ z : Z1 (flasqueData U G), ∃ a : C0All (flasqueData U G), d0 (flasqueData U G) a = z.1 := by
      intro z
      let zz : ∀ i j, ∀ x : { y : P // y ∈ U i ∧ y ∈ U j }, G x.1 := z.1
      let a : ∀ i, ∀ x : { y : P // y ∈ U i }, G x.1 := fun i x => zz (i0 x.1) i ⟨x.1, h0 x.1, x.2⟩
      refine ⟨a, ?_⟩
      funext i j x
      change a j ⟨x.1, x.2.2⟩ - a i ⟨x.1, x.2.1⟩ = zz i j x
      have := congrFun (congrFun (congrFun (congrFun z.2 (i0 x.1)) i) j) ⟨x.1, h0 x.1, x.2.1, x.2.2⟩
      change zz i j x - zz (i0 x.1) j ⟨x.1, h0 x.1, x.2.2⟩ + zz (i0 x.1) i ⟨x.1, h0 x.1, x.2.1⟩ = 0 at this
      rw [← sub_eq_zero, ← neg_eq_zero]
      rw [← this]
      simp only [a]
      abel
    refine ⟨h1, ?_, ?_⟩
    · intro y
      obtain ⟨z, rfl⟩ := mk_surj _ y
      exact (mk_zero_iff _ z).2 (h1 z)
    · intro w hw
      refine ⟨fun i j x => w (i0 x.1) i j ⟨x.1, h0 x.1, x.2.1, x.2.2⟩, ?_⟩
      intro i j k x hi hj hk
      have := hw (i0 x) i j k x (h0 x) hi hj hk
      dsimp only
      rw [← sub_eq_zero, ← neg_eq_zero, ← this]
      abel
  · refine ⟨S3, ?_, ?_, h1iso, ?_⟩
    · intro y
      obtain ⟨z, rfl⟩ := mk_surj _ y
      exact (mk_zero_iff _ z).2 ⟨0, rfl⟩
    · intro c
      apply Subtype.ext
      rfl
    · obtain ⟨e⟩ := h1iso
      refine ⟨e.symm 1, fun h => ?_⟩
      have := congrArg e h
      rw [e.apply_symm_apply, map_zero] at this
      exact one_ne_zero this
  · intro I P U ord s D h1 h2
    refine ⟨fun i j x hi hj => ?_, h2⟩
    have := h1 i j x hi hj
    omega
