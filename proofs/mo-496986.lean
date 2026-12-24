import OMAStatements.S_mo_496986

open OMA.S_mo_496986

namespace OMA_mo_496986

/-! ## Section 0: Basic Category and TauTopos Helpers -/

private def iso_refl (C : Cat) (A : C.Obj) : Iso C A A :=
  ⟨C.id A, C.id A, C.id_comp _, C.id_comp _⟩

private def iso_symm {C : Cat} {A B : C.Obj} (e : Iso C A B) : Iso C B A :=
  ⟨e.inv, e.hom, e.inv_hom, e.hom_inv⟩

private def iso_trans {C : Cat} {A B D : C.Obj} (e1 : Iso C A B) (e2 : Iso C B D) : Iso C A D :=
  ⟨C.comp e1.hom e2.hom, C.comp e2.inv e1.inv,
    by rw [C.comp_assoc, ← C.comp_assoc e2.hom, e2.hom_inv, C.id_comp, e1.hom_inv],
    by rw [C.comp_assoc, ← C.comp_assoc e1.inv, e1.inv_hom, C.id_comp, e2.inv_hom]⟩

private lemma iso_hom_mono {C : Cat} {A B : C.Obj} (e : Iso C A B) : IsMono C e.hom := by
  intro Z f g h
  have h1 := congrArg (fun u => C.comp u e.inv) h
  rw [C.comp_assoc, C.comp_assoc, e.hom_inv, C.comp_id, C.comp_id] at h1
  exact h1

private lemma mono_comp {C : Cat} {A B D : C.Obj} {f : C.Hom A B} {g : C.Hom B D}
    (hf : IsMono C f) (hg : IsMono C g) : IsMono C (C.comp f g) := by
  intro Z u v h
  rw [← C.comp_assoc, ← C.comp_assoc] at h
  exact hf _ _ (hg _ _ h)

private lemma mono_id (C : Cat) (A : C.Obj) : IsMono C (C.id A) := by
  intro Z u v h
  rwa [C.comp_id, C.comp_id] at h

private lemma mono_of_left_inv {C : Cat} {A B : C.Obj} {f : C.Hom A B} (g : C.Hom B A)
    (h : C.comp f g = C.id A) : IsMono C f := by
  intro Z u v huv
  have h1 := congrArg (fun w => C.comp w g) huv
  rw [C.comp_assoc, C.comp_assoc, h, C.comp_id, C.comp_id] at h1
  exact h1

private lemma mono_of_term (T : TauTopos) {B : T.Obj} (f : T.Hom T.term B) : IsMono T.toCat f := by
  intro Z u v _
  rw [T.termHom_uniq u, T.termHom_uniq v]

private lemma pair_comp (T : TauTopos) {W Z A B : T.Obj}
    (h : T.Hom W Z) (f : T.Hom Z A) (g : T.Hom Z B) :
    T.comp h (T.pair f g) = T.pair (T.comp h f) (T.comp h g) := by
  rw [T.pair_uniq (T.comp h (T.pair f g)), T.comp_assoc, T.pair_fst, T.comp_assoc, T.pair_snd]

private lemma pair_eq_iff (T : TauTopos) {Z A B : T.Obj} (u v : T.Hom Z (T.prod A B)) :
    u = v ↔ T.comp u T.fst = T.comp v T.fst ∧ T.comp u T.snd = T.comp v T.snd := by
  constructor
  · intro h; subst h; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    rw [T.pair_uniq u, T.pair_uniq v, h1, h2]

private lemma prodMap_id (T : TauTopos) (A B : T.Obj) :
    prodMap T (T.id A) (T.id B) = T.id (T.prod A B) := by
  dsimp only [prodMap]
  rw [T.comp_id, T.comp_id, T.pair_uniq (T.id (T.prod A B)), T.id_comp, T.id_comp]

private lemma prodMap_comp (T : TauTopos) {A B A' B' A'' B'' : T.Obj}
    (f : T.Hom A A') (g : T.Hom B B') (f' : T.Hom A' A'') (g' : T.Hom B' B'') :
    T.comp (prodMap T f g) (prodMap T f' g') = prodMap T (T.comp f f') (T.comp g g') := by
  dsimp only [prodMap]
  rw [pair_comp, ← T.comp_assoc, T.pair_fst, ← T.comp_assoc (T.pair _ _), T.pair_snd, T.comp_assoc, T.comp_assoc]

private lemma pair_prodMap (T : TauTopos) {Z A B A' B' : T.Obj}
    (u : T.Hom Z A) (v : T.Hom Z B) (f : T.Hom A A') (g : T.Hom B B') :
    T.comp (T.pair u v) (prodMap T f g) = T.pair (T.comp u f) (T.comp v g) := by
  dsimp only [prodMap]
  rw [pair_comp, ← T.comp_assoc, T.pair_fst, ← T.comp_assoc, T.pair_snd]

private lemma prodMap_mono (T : TauTopos) {A B A' B' : T.Obj}
    {f : T.Hom A A'} {g : T.Hom B B'} (hf : IsMono T.toCat f) (hg : IsMono T.toCat g) :
    IsMono T.toCat (prodMap T f g) := by
  intro Z u v h
  rw [pair_eq_iff] at h ⊢
  dsimp only [prodMap] at h
  rcases h with ⟨h1, h2⟩
  rw [T.comp_assoc, T.pair_fst, T.comp_assoc, T.pair_fst, ← T.comp_assoc, ← T.comp_assoc] at h1
  rw [T.comp_assoc, T.pair_snd, T.comp_assoc, T.pair_snd, ← T.comp_assoc, ← T.comp_assoc] at h2
  exact ⟨hf _ _ h1, hg _ _ h2⟩

private def prodIso (T : TauTopos) {A B A' B' : T.Obj}
    (e1 : Iso T.toCat A A') (e2 : Iso T.toCat B B') : Iso T.toCat (T.prod A B) (T.prod A' B') where
  hom := prodMap T e1.hom e2.hom
  inv := prodMap T e1.inv e2.inv
  hom_inv := by rw [prodMap_comp, e1.hom_inv, e2.hom_inv, prodMap_id]
  inv_hom := by rw [prodMap_comp, e1.inv_hom, e2.inv_hom, prodMap_id]

private lemma pbFst_mono (T : TauTopos) {A B D : T.Obj} (f : T.Hom A D) (g : T.Hom B D)
    (hg : IsMono T.toCat g) : IsMono T.toCat (T.pbFst f g) := by
  intro Z u v h
  apply T.pbLift_uniq u v h
  apply hg
  rw [T.comp_assoc, T.comp_assoc, ← T.pbComm, ← T.comp_assoc, ← T.comp_assoc, h]

private lemma eqToHom_trans (C : Cat) {A B D : C.Obj} (h1 : A = B) (h2 : B = D) :
    C.comp (eqToHom C h1) (eqToHom C h2) = eqToHom C (h1.trans h2) := by
  subst h1; subst h2; exact C.id_comp _

private lemma eqToHom_rfl (C : Cat) (A : C.Obj) : eqToHom C (rfl : A = A) = C.id A := rfl

private def eqToIso (C : Cat) {A B : C.Obj} (h : A = B) : Iso C A B where
  hom := eqToHom C h
  inv := eqToHom C h.symm
  hom_inv := by subst h; exact C.id_comp _
  inv_hom := by subst h; exact C.id_comp _

private lemma classify_comm' (T : TauTopos) {X A R : T.Obj} (r : T.Hom R (T.prod X A))
    (hr : IsMono T.toCat r) :
    T.comp (T.classifyMap r hr) (T.mem A) = T.comp r (prodMap T (T.classify r hr) (T.id A)) := by
  dsimp only [prodMap]
  rw [T.comp_id]
  exact T.classify_comm r hr

/-- Direct image `∃_m : PA ↪ PB` of a monomorphism `m : A ↪ B`. -/
private def directImage (T : TauTopos) {A B : T.Obj} (m : T.Hom A B) (hm : IsMono T.toCat m) :
    T.Hom (T.pow A) (T.pow B) :=
  T.classify (T.comp (T.mem A) (prodMap T (T.id (T.pow A)) m))
    (mono_comp (T.mem_mono A) (prodMap_mono T (mono_id T.toCat _) hm))

private lemma directImage_mono (T : TauTopos) {A B : T.Obj} (m : T.Hom A B) (hm : IsMono T.toCat m) :
    IsMono T.toCat (directImage T m hm) := by
  intro Z f g hfg
  let r := T.comp (T.mem A) (prodMap T (T.id (T.pow A)) m)
  have hr : IsMono T.toCat r := mono_comp (T.mem_mono A) (prodMap_mono T (mono_id T.toCat _) hm)
  -- Pull back ∈_A along f : Z → PA to get R_f ↪ Z × A
  let Rf := T.pb (prodMap T f (T.id A)) (T.mem A)
  let rf : T.Hom Rf (T.prod Z A) := T.pbFst (prodMap T f (T.id A)) (T.mem A)
  let uf : T.Hom Rf (T.memObj A) := T.pbSnd (prodMap T f (T.id A)) (T.mem A)
  have hrf_mono : IsMono T.toCat rf := pbFst_mono T _ _ (T.mem_mono A)
  have hrf_comm : T.comp rf (prodMap T f (T.id A)) = T.comp uf (T.mem A) := T.pbComm _ _
  -- Show both f and g classify rf
  have hcl_f : f = T.classify rf hrf_mono := by
    apply T.classify_uniq rf hrf_mono f uf
    · dsimp only [prodMap] at hrf_comm
      rw [T.comp_id] at hrf_comm
      exact hrf_comm.symm
    · intro W q1 q2 hq
      have hq' : T.comp q1 (prodMap T f (T.id A)) = T.comp q2 (T.mem A) := by
        dsimp only [prodMap]; rw [T.comp_id]; exact hq
      exact ⟨T.pbLift q1 q2 hq', T.pbLift_fst q1 q2 hq'⟩
  have hcl_g : g = T.classify rf hrf_mono := by
    -- First show rf ∘ (g × id_A) factors through mem A via directImage
    have hcomm_g : T.comp (T.comp uf (T.classifyMap r hr)) (T.mem B) =
        T.comp (T.comp rf (prodMap T (T.id Z) m)) (prodMap T (T.comp g (directImage T m hm)) (T.id B)) := by
      rw [T.comp_assoc, classify_comm' T r hr, ← T.comp_assoc, ← T.comp_assoc]
      dsimp only [r]
      rw [← hrf_comm, T.comp_assoc rf, T.comp_assoc rf, prodMap_comp, prodMap_comp]
      rw [T.comp_id, T.id_comp, T.comp_assoc rf, prodMap_comp, T.id_comp, T.comp_id]
      rw [show T.comp f (T.classify r hr) = T.comp g (directImage T m hm) from hfg]
    -- Lift rf ∘ (g × id_A) into memObj A via r
    have hq_lift : T.comp (T.comp rf (prodMap T g (T.id A))) (prodMap T (T.id (T.pow A)) m) =
        T.comp (T.comp rf (prodMap T (T.id Z) m)) (prodMap T g (T.id B)) := by
      rw [T.comp_assoc, T.comp_assoc, prodMap_comp, prodMap_comp, T.comp_id, T.id_comp, T.id_comp, T.comp_id]
    have hcomm_g2 : T.comp (T.comp (T.comp rf (prodMap T g (T.id A))) (prodMap T (T.id (T.pow A)) m))
        (T.pair (T.comp T.fst (directImage T m hm)) T.snd) =
        T.comp (T.comp uf (T.classifyMap r hr)) (T.mem B) := by
      rw [hq_lift, T.comp_assoc]
      have h1 : T.comp (prodMap T g (T.id B)) (T.pair (T.comp T.fst (directImage T m hm)) T.snd) =
          prodMap T (T.comp g (directImage T m hm)) (T.id B) := by
        dsimp only [prodMap]; rw [pair_comp, ← T.comp_assoc, T.pair_fst, T.comp_assoc, T.pair_snd, T.comp_id]
      rw [h1, hcomm_g]
    let ug : T.Hom Rf (T.memObj A) := T.classify_pbLift r hr _ _ hcomm_g2
    have hug : T.comp ug (T.mem A) = T.comp rf (prodMap T g (T.id A)) := by
      have h1 := T.classify_pbLift_fst r hr _ _ hcomm_g2
      dsimp only [r] at h1
      rw [← T.comp_assoc] at h1
      exact prodMap_mono T (mono_id T.toCat _) hm _ _ h1
    apply T.classify_uniq rf hrf_mono g ug
    · dsimp only [prodMap] at hug; rw [T.comp_id] at hug; exact hug
    · intro W q1 q2 hq
      have hq' : T.comp q1 (prodMap T g (T.id A)) = T.comp q2 (T.mem A) := by
        dsimp only [prodMap]; rw [T.comp_id]; exact hq
      have hq_r : T.comp (T.comp q1 (prodMap T (T.id Z) m)) (T.pair (T.comp T.fst (T.comp f (directImage T m hm))) T.snd) =
          T.comp (T.comp q2 (T.classifyMap r hr)) (T.mem B) := by
        rw [T.comp_assoc q2, classify_comm' T r hr, ← T.comp_assoc, ← T.comp_assoc]
        dsimp only [r]
        rw [← T.comp_assoc q2, ← hq', T.comp_assoc q1, T.comp_assoc q1, prodMap_comp, T.comp_assoc q1, prodMap_comp]
        rw [T.comp_id, T.id_comp, T.comp_id, show T.comp g (T.classify r hr) = T.comp f (directImage T m hm) from hfg.symm]
        congr 1
        dsimp only [prodMap]
        rw [pair_comp, ← T.comp_assoc (T.pair _ _), ← T.comp_assoc (T.pair _ _), T.pair_fst, T.comp_id, T.comp_assoc, T.pair_snd]
      have hq_r2 : T.comp (T.comp (T.comp q1 (prodMap T f (T.id A))) (prodMap T (T.id (T.pow A)) m))
          (T.pair (T.comp T.fst (directImage T m hm)) T.snd) =
          T.comp (T.comp q2 (T.classifyMap r hr)) (T.mem B) := by
        rw [← hq_r, T.comp_assoc, T.comp_assoc, T.comp_assoc]
        congr 1
        rw [pair_eq_iff]
        constructor
        · dsimp only [prodMap]
          simp only [T.comp_assoc, T.pair_fst, T.comp_id]
          rw [← T.comp_assoc (T.pair T.fst _), T.pair_fst,
            ← T.comp_assoc (T.pair _ _), T.pair_fst, T.comp_assoc, ← T.comp_assoc (T.pair T.fst _), T.pair_fst]
        · dsimp only [prodMap]
          simp only [T.comp_assoc, T.pair_snd, T.comp_id]
          rw [← T.comp_assoc (T.pair _ _), T.pair_snd]
      let w2 : T.Hom W (T.memObj A) := T.classify_pbLift r hr _ _ hq_r2
      have hw2 : T.comp w2 (T.mem A) = T.comp q1 (prodMap T f (T.id A)) := by
        have h1 := T.classify_pbLift_fst r hr _ _ hq_r2
        dsimp only [r] at h1
        rw [← T.comp_assoc] at h1
        exact prodMap_mono T (mono_id T.toCat _) hm _ _ h1
      exact ⟨T.pbLift q1 w2 hw2.symm, T.pbLift_fst q1 w2 hw2.symm⟩
  exact hcl_f.trans hcl_g.symm

/-! ## Section 1: Recovery of Exponentials in any τ-Topos (Mikkelsen's Construction) -/

private def diagHom (T : TauTopos) (B : T.Obj) : T.Hom B (T.prod B B) :=
  T.pair (T.id B) (T.id B)

private lemma diagHom_mono (T : TauTopos) (B : T.Obj) : IsMono T.toCat (diagHom T B) :=
  mono_of_left_inv T.fst (T.pair_fst (T.id B) (T.id B))

private def singHom (T : TauTopos) (B : T.Obj) : T.Hom B (T.pow B) :=
  T.classify (diagHom T B) (diagHom_mono T B)

private lemma singHom_mono (T : TauTopos) (B : T.Obj) : IsMono T.toCat (singHom T B) := by
  intro Z f g hfg
  have hcomm : T.comp (T.pair g f) (T.pair (T.comp T.fst (singHom T B)) T.snd) =
      T.comp (T.comp f (T.classifyMap (diagHom T B) (diagHom_mono T B))) (T.mem B) := by
    rw [T.comp_assoc, T.classify_comm, ← T.comp_assoc]
    dsimp only [diagHom, singHom]
    rw [pair_eq_iff]
    constructor
    · simp only [T.comp_assoc, T.pair_fst]
      rw [← T.comp_assoc (T.pair _ _), T.pair_fst, ← T.comp_assoc (T.pair _ _), T.pair_fst, T.id_comp]
      exact hfg.symm
    · simp only [T.comp_assoc, T.pair_snd, T.comp_id]
  let v := T.classify_pbLift (diagHom T B) (diagHom_mono T B) (T.pair g f) _ hcomm
  have hv : T.comp v (diagHom T B) = T.pair g f :=
    T.classify_pbLift_fst (diagHom T B) (diagHom_mono T B) (T.pair g f) _ hcomm
  have h1 : v = g := by
    have := congrArg (fun w => T.comp w T.fst) hv
    dsimp only [diagHom] at this
    rw [T.comp_assoc, T.pair_fst, T.comp_id, T.pair_fst] at this
    exact this
  have h2 : v = f := by
    have := congrArg (fun w => T.comp w T.snd) hv
    dsimp only [diagHom] at this
    rw [T.comp_assoc, T.pair_snd, T.comp_id, T.pair_snd] at this
    exact this
  exact h2.symm.trans h1

private lemma singHom_mem_iff (T : TauTopos) {Z B : T.Obj} (h k : T.Hom Z B) :
    (∃ u : T.Hom Z (T.memObj B), T.comp u (T.mem B) = T.pair (T.comp h (singHom T B)) k) ↔ h = k := by
  constructor
  · rintro ⟨u, hu⟩
    have hcomm : T.comp (T.pair h k) (T.pair (T.comp T.fst (singHom T B)) T.snd) = T.comp u (T.mem B) := by
      rw [hu, pair_comp, ← T.comp_assoc, T.pair_fst, T.pair_snd]
    let v := T.classify_pbLift (diagHom T B) (diagHom_mono T B) (T.pair h k) u hcomm
    have hv := T.classify_pbLift_fst (diagHom T B) (diagHom_mono T B) (T.pair h k) u hcomm
    have h1 := congrArg (fun w => T.comp w T.fst) hv
    have h2 := congrArg (fun w => T.comp w T.snd) hv
    dsimp only [diagHom] at h1 h2
    rw [T.comp_assoc, T.pair_fst, T.comp_id, T.pair_fst] at h1
    rw [T.comp_assoc, T.pair_snd, T.comp_id, T.pair_snd] at h2
    exact h1.symm.trans h2
  · intro heq
    subst heq
    refine ⟨T.comp h (T.classifyMap (diagHom T B) (diagHom_mono T B)), ?_⟩
    rw [T.comp_assoc, T.classify_comm, ← T.comp_assoc]
    dsimp only [diagHom, singHom]
    rw [pair_eq_iff]
    constructor
    · simp only [T.comp_assoc, T.pair_fst]
      rw [← T.comp_assoc (T.pair _ _), T.pair_fst, T.id_comp]
    · simp only [T.comp_assoc, T.pair_snd, T.comp_id]

private def assocL (T : TauTopos) (X A B : T.Obj) :
    T.Hom (T.prod X (T.prod A B)) (T.prod (T.prod X A) B) :=
  T.pair (T.pair T.fst (T.comp T.snd T.fst)) (T.comp T.snd T.snd)

private def assocR (T : TauTopos) (X A B : T.Obj) :
    T.Hom (T.prod (T.prod X A) B) (T.prod X (T.prod A B)) :=
  T.pair (T.comp T.fst T.fst) (T.pair (T.comp T.fst T.snd) T.snd)

private lemma assocL_assocR (T : TauTopos) (X A B : T.Obj) :
    T.comp (assocL T X A B) (assocR T X A B) = T.id (T.prod X (T.prod A B)) := by
  dsimp only [assocL, assocR]
  rw [pair_eq_iff, T.id_comp, T.id_comp, T.comp_assoc, T.pair_fst, ← T.comp_assoc, T.pair_fst, T.pair_fst]
  refine ⟨rfl, ?_⟩
  rw [T.comp_assoc, T.pair_snd, pair_eq_iff, T.comp_assoc, T.pair_fst, ← T.comp_assoc, T.pair_fst, T.pair_snd,
    T.comp_assoc, T.pair_snd, T.pair_snd]
  exact ⟨rfl, rfl⟩

private lemma assocR_assocL (T : TauTopos) (X A B : T.Obj) :
    T.comp (assocR T X A B) (assocL T X A B) = T.id (T.prod (T.prod X A) B) := by
  dsimp only [assocL, assocR]
  rw [pair_eq_iff, T.id_comp, T.id_comp]
  refine ⟨?_, ?_⟩
  · rw [T.comp_assoc, T.pair_fst, pair_eq_iff, T.comp_assoc, T.pair_fst, T.pair_fst,
      T.comp_assoc, T.pair_snd, ← T.comp_assoc, T.pair_snd, T.pair_fst]
    exact ⟨rfl, rfl⟩
  · rw [T.comp_assoc, T.pair_snd, ← T.comp_assoc, T.pair_snd, T.pair_snd]

private lemma assocL_mono (T : TauTopos) (X A B : T.Obj) : IsMono T.toCat (assocL T X A B) :=
  mono_of_left_inv (assocR T X A B) (assocL_assocR T X A B)

private def evRel (T : TauTopos) (A B : T.Obj) :
    T.Hom (T.prod (T.pow (T.prod A B)) A) (T.pow B) :=
  T.classify (T.comp (T.mem (T.prod A B)) (assocL T (T.pow (T.prod A B)) A B))
    (mono_comp (T.mem_mono (T.prod A B)) (assocL_mono T _ A B))

private lemma evRel_mem_iff (T : TauTopos) {Z A B : T.Obj}
    (z1 : T.Hom Z (T.pow (T.prod A B))) (z2 : T.Hom Z A) (z3 : T.Hom Z B) :
    (∃ u : T.Hom Z (T.memObj B), T.comp u (T.mem B) = T.pair (T.comp (T.pair z1 z2) (evRel T A B)) z3) ↔
    (∃ v : T.Hom Z (T.memObj (T.prod A B)), T.comp v (T.mem (T.prod A B)) = T.pair z1 (T.pair z2 z3)) := by
  let r := T.comp (T.mem (T.prod A B)) (assocL T (T.pow (T.prod A B)) A B)
  have hr : IsMono T.toCat r := mono_comp (T.mem_mono (T.prod A B)) (assocL_mono T _ A B)
  constructor
  · rintro ⟨u, hu⟩
    have hcomm : T.comp (T.pair (T.pair z1 z2) z3) (T.pair (T.comp T.fst (evRel T A B)) T.snd) =
        T.comp u (T.mem B) := by
      rw [hu, pair_comp, ← T.comp_assoc, T.pair_fst, T.pair_snd]
    let v := T.classify_pbLift r hr (T.pair (T.pair z1 z2) z3) u hcomm
    have hv := T.classify_pbLift_fst r hr (T.pair (T.pair z1 z2) z3) u hcomm
    refine ⟨v, ?_⟩
    have hv' := congrArg (fun w => T.comp w (assocR T (T.pow (T.prod A B)) A B)) hv
    dsimp only [r] at hv'
    rw [T.comp_assoc, T.comp_assoc, assocL_assocR, T.comp_id] at hv'
    rw [hv']
    dsimp only [assocR]
    rw [pair_comp, ← T.comp_assoc, T.pair_fst, T.pair_fst, pair_comp, ← T.comp_assoc, T.pair_fst, T.pair_snd, T.pair_snd]
  · rintro ⟨v, hv⟩
    refine ⟨T.comp v (T.classifyMap r hr), ?_⟩
    rw [T.comp_assoc, T.classify_comm, ← T.comp_assoc]
    dsimp only [r]
    rw [← T.comp_assoc, hv]
    dsimp only [assocL]
    rw [pair_eq_iff]
    constructor
    · simp only [T.comp_assoc, T.pair_fst]
      rw [← T.comp_assoc (T.pair (T.pair _ _) _), T.pair_fst, ← T.comp_assoc]
      congr 1
      rw [pair_eq_iff]
      constructor
      · rw [T.comp_assoc, T.pair_fst, T.pair_fst, T.pair_fst]
      · rw [T.comp_assoc, T.pair_snd, ← T.comp_assoc, T.pair_snd, T.pair_fst, T.pair_snd]
    · simp only [T.comp_assoc, T.pair_snd]
      rw [← T.comp_assoc (T.pair _ _), T.pair_snd, T.pair_snd]

private def allAHom (T : TauTopos) (A : T.Obj) : T.Hom T.term (T.pow A) :=
  T.classify (T.id (T.prod T.term A)) (mono_id T.toCat _)

private abbrev expU (T : TauTopos) (A B : T.Obj) : T.Obj :=
  T.pb (evRel T A B) (singHom T B)

private def expChiU (T : TauTopos) (A B : T.Obj) : T.Hom (T.pow (T.prod A B)) (T.pow A) :=
  T.classify (T.pbFst (evRel T A B) (singHom T B))
    (pbFst_mono T (evRel T A B) (singHom T B) (singHom_mono T B))

private abbrev expObj (T : TauTopos) (A B : T.Obj) : T.Obj :=
  T.pb (expChiU T A B) (allAHom T A)

private def expIncl (T : TauTopos) (A B : T.Obj) : T.Hom (expObj T A B) (T.pow (T.prod A B)) :=
  T.pbFst (expChiU T A B) (allAHom T A)

private lemma expIncl_mono (T : TauTopos) (A B : T.Obj) : IsMono T.toCat (expIncl T A B) :=
  pbFst_mono T (expChiU T A B) (allAHom T A) (mono_of_term T (allAHom T A))

private def expLiftU (T : TauTopos) (A B : T.Obj) :
    T.Hom (T.prod (expObj T A B) A) (expU T A B) :=
  let u1 := T.pbFst (evRel T A B) (singHom T B)
  have hu1 : IsMono T.toCat u1 := pbFst_mono T (evRel T A B) (singHom T B) (singHom_mono T B)
  have hcomm : T.comp (prodMap T (expIncl T A B) (T.id A)) (T.pair (T.comp T.fst (expChiU T A B)) T.snd) =
      T.comp (T.comp (prodMap T (T.pbSnd (expChiU T A B) (allAHom T A)) (T.id A))
        (T.classifyMap (T.id (T.prod T.term A)) (mono_id T.toCat _))) (T.mem A) := by
    rw [T.comp_assoc, T.classify_comm, T.id_comp]
    dsimp only [prodMap, expIncl]
    rw [pair_eq_iff]
    constructor
    · simp only [T.comp_assoc, T.pair_fst, T.comp_id]
      rw [← T.comp_assoc (T.pair _ _), T.pair_fst, T.comp_assoc, T.pbComm,
        ← T.comp_assoc (T.pair _ _), T.pair_fst, T.comp_assoc]
      rfl
    · simp only [T.comp_assoc, T.pair_snd, T.comp_id]
  T.classify_pbLift u1 hu1 (prodMap T (expIncl T A B) (T.id A)) _ hcomm

private def expEv (T : TauTopos) (A B : T.Obj) : T.Hom (T.prod (expObj T A B) A) B :=
  T.comp (expLiftU T A B) (T.pbSnd (evRel T A B) (singHom T B))

private lemma expEv_sing (T : TauTopos) (A B : T.Obj) :
    T.comp (expEv T A B) (singHom T B) = T.comp (prodMap T (expIncl T A B) (T.id A)) (evRel T A B) := by
  dsimp only [expEv]
  rw [T.comp_assoc, ← T.pbComm, ← T.comp_assoc]
  have h1 : T.comp (expLiftU T A B) (T.pbFst (evRel T A B) (singHom T B)) =
      prodMap T (expIncl T A B) (T.id A) :=
    T.classify_pbLift_fst _ _ _ _ _
  rw [h1]

private def graphOf (T : TauTopos) {X A B : T.Obj} (f : T.Hom (T.prod X A) B) :
    T.Hom (T.prod X A) (T.prod X (T.prod A B)) :=
  T.pair T.fst (T.pair T.snd f)

private lemma graphOf_mono (T : TauTopos) {X A B : T.Obj} (f : T.Hom (T.prod X A) B) :
    IsMono T.toCat (graphOf T f) :=
  mono_of_left_inv (T.pair T.fst (T.comp T.snd T.fst)) (by
    dsimp only [graphOf]
    rw [pair_comp, T.pair_fst, ← T.comp_assoc, T.pair_snd, T.pair_fst,
      T.pair_uniq (T.id (T.prod X A)), T.id_comp, T.id_comp])

private lemma exp_isExponential (T : TauTopos) (A B : T.Obj) :
    IsExponential T.toCat T.prod (prodMap T) A B (expObj T A B) (expEv T A B) := by
  intro X f
  let gf := graphOf T f
  have hgf : IsMono T.toCat gf := graphOf_mono T f
  let χf := T.classify gf hgf
  -- Step 1: (χf × id_A) ∘ evRel = f ∘ singHom B
  have hχf_evRel : T.comp (prodMap T χf (T.id A)) (evRel T A B) = T.comp f (singHom T B) := by
    let gr : T.Hom (T.prod X A) (T.prod (T.prod X A) B) := T.pair (T.id (T.prod X A)) f
    have hgr : IsMono T.toCat gr := mono_of_left_inv T.fst (T.pair_fst _ _)
    have h1 : T.comp (prodMap T χf (T.id A)) (evRel T A B) = T.classify gr hgr := by
      -- Show evRel ∘ (χf × id_A) classifies gr
      have hu_ex : ∃ u : T.Hom (T.prod X A) (T.memObj B),
          T.comp u (T.mem B) = T.pair (T.comp (T.pair (T.comp T.fst χf) T.snd) (evRel T A B)) f := by
        rw [evRel_mem_iff]
        refine ⟨T.classifyMap gf hgf, ?_⟩
        rw [T.classify_comm]
        dsimp only [gf, graphOf]
        rw [pair_comp, ← T.comp_assoc, T.pair_fst, T.pair_snd]
        rfl
      rcases hu_ex with ⟨u, hu⟩
      apply T.classify_uniq gr hgr _ u
      · rw [hu]
        dsimp only [gr, prodMap]
        rw [pair_comp, ← T.comp_assoc, T.pair_fst, T.id_comp, T.comp_id, T.pair_snd]
      · intro Z q1 q2 hq
        have hq' : T.comp q2 (T.mem B) =
            T.pair (T.comp (T.pair (T.comp (T.comp q1 T.fst) (T.comp T.fst χf)) (T.comp (T.comp q1 T.fst) T.snd))
              (evRel T A B)) (T.comp q1 T.snd) := by
          rw [← hq, pair_comp, ← T.comp_assoc, ← T.comp_assoc]
          dsimp only [prodMap]
          rw [pair_comp, T.comp_id]
        have hv_ex : ∃ v : T.Hom Z (T.memObj (T.prod A B)),
            T.comp v (T.mem (T.prod A B)) =
              T.pair (T.comp (T.comp q1 T.fst) (T.comp T.fst χf))
                (T.pair (T.comp (T.comp q1 T.fst) T.snd) (T.comp q1 T.snd)) :=
          (evRel_mem_iff T _ _ _).mp ⟨q2, hq'⟩
        rcases hv_ex with ⟨v, hv⟩
        let q1' : T.Hom Z (T.prod X (T.prod A B)) :=
          T.pair (T.comp (T.comp q1 T.fst) T.fst) (T.pair (T.comp (T.comp q1 T.fst) T.snd) (T.comp q1 T.snd))
        have hcomm : T.comp q1' (T.pair (T.comp T.fst χf) T.snd) = T.comp v (T.mem (T.prod A B)) := by
          rw [hv]; dsimp only [q1']; rw [pair_comp, ← T.comp_assoc, T.pair_fst, T.pair_snd, T.comp_assoc]
        let w := T.classify_pbLift gf hgf q1' v hcomm
        have hw : T.comp w (T.pair T.fst (T.pair T.snd f)) = q1' := T.classify_pbLift_fst gf hgf q1' v hcomm
        refine ⟨w, ?_⟩
        dsimp only [gr]
        rw [pair_eq_iff, T.comp_assoc, T.pair_fst, T.comp_id, T.comp_assoc, T.pair_snd]
        have hw1 := congrArg (fun z => T.comp z T.fst) hw
        have hw2 := congrArg (fun z => T.comp (T.comp z T.snd) T.fst) hw
        have hw3 := congrArg (fun z => T.comp (T.comp z T.snd) T.snd) hw
        dsimp only [q1'] at hw1 hw2 hw3
        rw [T.comp_assoc w, T.pair_fst, T.pair_fst] at hw1
        rw [T.comp_assoc w, T.pair_snd, T.comp_assoc w, T.pair_fst, T.pair_snd, T.pair_fst] at hw2
        rw [T.comp_assoc w, T.pair_snd, T.comp_assoc w, T.pair_snd, T.pair_snd, T.pair_snd] at hw3
        exact ⟨(pair_eq_iff T _ _).mpr ⟨hw1, hw2⟩, hw3⟩
    have h2 : T.comp f (singHom T B) = T.classify gr hgr := by
      apply T.classify_uniq gr hgr _ (T.comp f (T.classifyMap (diagHom T B) (diagHom_mono T B)))
      · rw [T.comp_assoc, T.classify_comm, ← T.comp_assoc]
        dsimp only [gr, diagHom, singHom]
        rw [pair_eq_iff]
        constructor
        · simp only [T.comp_assoc, T.pair_fst]
          rw [← T.comp_assoc (T.pair _ _), T.pair_fst, T.id_comp, ← T.comp_assoc (T.pair _ _), T.pair_fst, T.id_comp]
        · simp only [T.comp_assoc, T.pair_snd, T.comp_id]
      · intro Z q1 q2 hq
        have hq' : T.comp q2 (T.mem B) = T.pair (T.comp (T.comp (T.comp q1 T.fst) f) (singHom T B)) (T.comp q1 T.snd) := by
          rw [← hq, pair_comp, ← T.comp_assoc, ← T.comp_assoc]
        have heq : T.comp (T.comp q1 T.fst) f = T.comp q1 T.snd :=
          (singHom_mem_iff T _ _).mp ⟨q2, hq'⟩
        refine ⟨T.comp q1 T.fst, ?_⟩
        dsimp only [gr]
        rw [pair_comp, T.comp_id, heq, ← T.pair_uniq q1]
    exact h1.trans h2.symm
  -- Step 2: χf ∘ expChiU = termHom X ∘ allAHom
  have hχf_all : T.comp χf (expChiU T A B) = T.comp (T.termHom X) (allAHom T A) := by
    let u1 := T.pbFst (evRel T A B) (singHom T B)
    have hu1 : IsMono T.toCat u1 := pbFst_mono T (evRel T A B) (singHom T B) (singHom_mono T B)
    let wU : T.Hom (T.prod X A) (expU T A B) := T.pbLift (prodMap T χf (T.id A)) f hχf_evRel
    have hwU : T.comp wU u1 = prodMap T χf (T.id A) := T.pbLift_fst _ _ hχf_evRel
    have h1 : T.comp χf (expChiU T A B) = T.classify (T.id (T.prod X A)) (mono_id T.toCat _) := by
      apply T.classify_uniq (T.id (T.prod X A)) (mono_id T.toCat _) _ (T.comp wU (T.classifyMap u1 hu1))
      · rw [T.comp_assoc, T.classify_comm, ← T.comp_assoc, hwU, T.id_comp]
        dsimp only [prodMap]
        rw [pair_comp, ← T.comp_assoc, T.pair_fst, T.comp_assoc, T.pair_snd, T.comp_id]
        rfl
      · intro Z q1 _ _
        exact ⟨q1, T.comp_id q1⟩
    have h2 : T.comp (T.termHom X) (allAHom T A) = T.classify (T.id (T.prod X A)) (mono_id T.toCat _) := by
      apply T.classify_uniq (T.id (T.prod X A)) (mono_id T.toCat _) _
        (T.comp (prodMap T (T.termHom X) (T.id A)) (T.classifyMap (T.id (T.prod T.term A)) (mono_id T.toCat _)))
      · rw [T.comp_assoc, T.classify_comm, T.id_comp, T.id_comp]
        dsimp only [prodMap]
        rw [pair_comp, ← T.comp_assoc, T.pair_fst, T.comp_assoc, T.pair_snd, T.comp_id]
        rfl
      · intro Z q1 _ _
        exact ⟨q1, T.comp_id q1⟩
    exact h1.trans h2.symm
  -- Step 3: Lift χf to h : X → expObj T A B
  let h : T.Hom X (expObj T A B) := T.pbLift χf (T.termHom X) hχf_all
  have hh_incl : T.comp h (expIncl T A B) = χf := T.pbLift_fst χf (T.termHom X) hχf_all
  have hh_ev : T.comp (prodMap T h (T.id A)) (expEv T A B) = f := by
    apply singHom_mono T B
    rw [T.comp_assoc, expEv_sing, ← T.comp_assoc, prodMap_comp, hh_incl, T.id_comp, hχf_evRel]
  refine ⟨h, hh_ev, ?_⟩
  -- Step 4: Uniqueness of h'
  intro h' hh'
  apply expIncl_mono T A B
  rw [hh_incl]
  -- Show h' ∘ expIncl classifies gf
  have hv_ex : ∃ v : T.Hom (T.prod X A) (T.memObj (T.prod A B)),
      T.comp v (T.mem (T.prod A B)) = T.pair (T.comp T.fst (T.comp h' (expIncl T A B))) (T.pair T.snd f) := by
    rw [← evRel_mem_iff]
    have hpair_ev : T.comp (T.pair (T.comp T.fst (T.comp h' (expIncl T A B))) T.snd) (evRel T A B) =
        T.comp f (singHom T B) := by
      have h1 : T.pair (T.comp T.fst (T.comp h' (expIncl T A B))) T.snd =
          T.comp (prodMap T h' (T.id A)) (prodMap T (expIncl T A B) (T.id A)) := by
        rw [prodMap_comp, T.id_comp]; dsimp only [prodMap]; rw [T.comp_id]
      rw [h1, T.comp_assoc, ← expEv_sing, ← T.comp_assoc, hh']
    rw [hpair_ev]
    exact (singHom_mem_iff T f f).mpr rfl
  apply T.classify_uniq gf hgf (T.comp h' (expIncl T A B)) (Classical.choose hv_ex)
  · rw [Classical.choose_spec hv_ex]
    dsimp only [gf, graphOf]
    rw [pair_comp, ← T.comp_assoc (T.pair _ _), T.pair_fst, T.pair_snd]
  · intro Z q1 q2 hq
    have hq_mem : T.comp q2 (T.mem (T.prod A B)) =
        T.pair (T.comp (T.comp q1 T.fst) (T.comp h' (expIncl T A B)))
          (T.pair (T.comp (T.comp q1 T.snd) T.fst) (T.comp (T.comp q1 T.snd) T.snd)) := by
      rw [← hq, pair_comp, ← T.comp_assoc, ← T.pair_uniq (T.comp q1 T.snd)]
    have hu_ex := (evRel_mem_iff T _ _ _).mpr ⟨q2, hq_mem⟩
    have hpair_ev : T.comp (T.pair (T.comp (T.comp q1 T.fst) (T.comp h' (expIncl T A B)))
        (T.comp (T.comp q1 T.snd) T.fst)) (evRel T A B) =
        T.comp (T.comp (T.pair (T.comp q1 T.fst) (T.comp (T.comp q1 T.snd) T.fst)) f) (singHom T B) := by
      have h1 : T.pair (T.comp (T.comp q1 T.fst) (T.comp h' (expIncl T A B)))
          (T.comp (T.comp q1 T.snd) T.fst) =
          T.comp (T.pair (T.comp q1 T.fst) (T.comp (T.comp q1 T.snd) T.fst))
            (T.comp (prodMap T h' (T.id A)) (prodMap T (expIncl T A B) (T.id A))) := by
        rw [prodMap_comp, T.id_comp, pair_prodMap, T.comp_id]
      rw [h1, T.comp_assoc, T.comp_assoc (prodMap T h' (T.id A)), ← expEv_sing,
        ← T.comp_assoc (prodMap T h' (T.id A)), hh', ← T.comp_assoc]
    rw [hpair_ev] at hu_ex
    have heq : T.comp (T.pair (T.comp q1 T.fst) (T.comp (T.comp q1 T.snd) T.fst)) f =
        T.comp (T.comp q1 T.snd) T.snd := (singHom_mem_iff T _ _).mp hu_ex
    refine ⟨T.pair (T.comp q1 T.fst) (T.comp (T.comp q1 T.snd) T.fst), ?_⟩
    dsimp only [gf, graphOf]
    rw [pair_comp, T.pair_fst, pair_comp, T.pair_snd, heq, ← T.pair_uniq (T.comp q1 T.snd), ← T.pair_uniq q1]

/-! ## Section 2: Automatic Preservation of Exponentials by Logical Functors -/

private noncomputable def logicalProdIso {E F : TauTopos} (Φ : LogicalFunctor E F) (A B : E.Obj) :
    Iso F.toCat (Φ.mapObj (E.prod A B)) (F.prod (Φ.mapObj A) (Φ.mapObj B)) :=
  let hP := Φ.pres_prod A B (Z := F.prod (Φ.mapObj A) (Φ.mapObj B)) F.fst F.snd
  let invH := Classical.choose hP
  have hinv : F.comp invH (Φ.mapHom (@E.fst A B)) = F.fst ∧
      F.comp invH (Φ.mapHom (@E.snd A B)) = F.snd := (Classical.choose_spec hP).1
  have hhom_inv : F.comp (logicalProdComp Φ A B) invH = F.id (Φ.mapObj (E.prod A B)) := by
    have hU := Φ.pres_prod A B (Z := Φ.mapObj (E.prod A B)) (Φ.mapHom (@E.fst A B)) (Φ.mapHom (@E.snd A B))
    have hu1 : F.comp (F.comp (logicalProdComp Φ A B) invH) (Φ.mapHom (@E.fst A B)) = Φ.mapHom (@E.fst A B) ∧
        F.comp (F.comp (logicalProdComp Φ A B) invH) (Φ.mapHom (@E.snd A B)) = Φ.mapHom (@E.snd A B) := by
      dsimp only [logicalProdComp]
      rw [F.comp_assoc, hinv.1, F.pair_fst, F.comp_assoc, hinv.2, F.pair_snd]
      exact ⟨rfl, rfl⟩
    have hu2 : F.comp (F.id _) (Φ.mapHom (@E.fst A B)) = Φ.mapHom (@E.fst A B) ∧
        F.comp (F.id _) (Φ.mapHom (@E.snd A B)) = Φ.mapHom (@E.snd A B) :=
      ⟨F.id_comp _, F.id_comp _⟩
    exact ((Classical.choose_spec hU).2 _ hu1).trans ((Classical.choose_spec hU).2 _ hu2).symm
  have hinv_hom : F.comp invH (logicalProdComp Φ A B) = F.id (F.prod (Φ.mapObj A) (Φ.mapObj B)) := by
    dsimp only [logicalProdComp]
    rw [pair_comp, hinv.1, hinv.2, F.pair_uniq (F.id _), F.id_comp, F.id_comp]
  ⟨logicalProdComp Φ A B, invH, hhom_inv, hinv_hom⟩

private lemma logicalProdComp_natural {E F : TauTopos} (Φ : LogicalFunctor E F)
    {A B A' B' : E.Obj} (f : E.Hom A A') (g : E.Hom B B') :
    F.comp (Φ.mapHom (prodMap E f g)) (logicalProdComp Φ A' B') =
    F.comp (logicalProdComp Φ A B) (prodMap F (Φ.mapHom f) (Φ.mapHom g)) := by
  dsimp only [logicalProdComp, prodMap]
  rw [pair_comp, ← Φ.map_comp, E.pair_fst, ← Φ.map_comp, E.pair_snd,
    Φ.map_comp, Φ.map_comp, pair_comp, ← F.comp_assoc, F.pair_fst, ← F.comp_assoc, F.pair_snd]

private noncomputable def expIsoOfIsExp {C : Cat} {prod : C.Obj → C.Obj → C.Obj}
    {prodMap : ∀ {A B A' B' : C.Obj}, C.Hom A A' → C.Hom B B' → C.Hom (prod A B) (prod A' B')}
    (hpm_id : ∀ A B, prodMap (C.id A) (C.id B) = C.id (prod A B))
    (hpm_comp : ∀ {A B A' B' A'' B''} (f : C.Hom A A') (g : C.Hom B B')
      (f' : C.Hom A' A'') (g' : C.Hom B' B''),
      C.comp (prodMap f g) (prodMap f' g') = prodMap (C.comp f f') (C.comp g g'))
    {A B E1 E2 : C.Obj} {ev1 : C.Hom (prod E1 A) B} {ev2 : C.Hom (prod E2 A) B}
    (h1 : IsExponential C prod prodMap A B E1 ev1)
    (h2 : IsExponential C prod prodMap A B E2 ev2) :
    Iso C E1 E2 :=
  let φ := Classical.choose (h2 E1 ev1)
  have hφ : C.comp (prodMap φ (C.id A)) ev2 = ev1 := (Classical.choose_spec (h2 E1 ev1)).1
  let ψ := Classical.choose (h1 E2 ev2)
  have hψ : C.comp (prodMap ψ (C.id A)) ev1 = ev2 := (Classical.choose_spec (h1 E2 ev2)).1
  have hφψ : C.comp φ ψ = C.id E1 := by
    have hcomp : C.comp (prodMap (C.comp φ ψ) (C.id A)) ev1 = ev1 := by
      rw [← C.id_comp (C.id A), ← hpm_comp, C.comp_assoc, hψ, hφ]
    have hid : C.comp (prodMap (C.id E1) (C.id A)) ev1 = ev1 := by
      rw [hpm_id, C.id_comp]
    exact ((Classical.choose_spec (h1 E1 ev1)).2 _ hcomp).trans
      ((Classical.choose_spec (h1 E1 ev1)).2 _ hid).symm
  have hψφ : C.comp ψ φ = C.id E2 := by
    have hcomp : C.comp (prodMap (C.comp ψ φ) (C.id A)) ev2 = ev2 := by
      rw [← C.id_comp (C.id A), ← hpm_comp, C.comp_assoc, hφ, hψ]
    have hid : C.comp (prodMap (C.id E2) (C.id A)) ev2 = ev2 := by
      rw [hpm_id, C.id_comp]
    exact ((Classical.choose_spec (h2 E2 ev2)).2 _ hcomp).trans
      ((Classical.choose_spec (h2 E2 ev2)).2 _ hid).symm
  ⟨φ, ψ, hφψ, hψφ⟩

private lemma isExp_of_iso (F : TauTopos) {A B E1 E2 : F.Obj}
    {ev1 : F.Hom (F.prod E1 A) B} (h1 : IsExponential F.toCat F.prod (prodMap F) A B E1 ev1)
    (e : Iso F.toCat E1 E2) :
    IsExponential F.toCat F.prod (prodMap F) A B E2 (F.comp (prodMap F e.inv (F.id A)) ev1) := by
  intro X f
  rcases h1 X f with ⟨h, hh, huniq⟩
  refine ⟨F.comp h e.hom, ?_, ?_⟩
  · rw [← F.comp_assoc, prodMap_comp, F.comp_assoc, e.hom_inv, F.comp_id, F.id_comp, hh]
  · intro h' hh'
    have h'inv : F.comp h' e.inv = h := by
      apply huniq
      dsimp only
      rw [← F.id_comp (F.id A), ← prodMap_comp, F.comp_assoc, hh']
    have := congrArg (fun u => F.comp u e.hom) h'inv
    rw [F.comp_assoc, e.inv_hom, F.comp_id] at this
    exact this

private noncomputable def logicalPowIso {E F : TauTopos} (Φ : LogicalFunctor E F) (A : E.Obj) :
    { pIso : Iso F.toCat (Φ.mapObj (E.pow A)) (F.pow (Φ.mapObj A)) //
      ∃ (mIso : Iso F.toCat (Φ.mapObj (E.memObj A)) (F.memObj (Φ.mapObj A))),
        F.comp mIso.hom (F.mem (Φ.mapObj A)) =
        F.comp (F.comp (Φ.mapHom (E.mem A)) (logicalProdComp Φ (E.pow A) A))
          (prodMap F pIso.hom (F.id (Φ.mapObj A))) } := by
  let rΦ := F.comp (Φ.mapHom (E.mem A)) (logicalProdComp Φ (E.pow A) A)
  have hPΦ := Φ.pres_pow A
  have hrΦ_mono : IsMono F.toCat rΦ := hPΦ.1
  let χ := F.classify rΦ hrΦ_mono
  let u := F.classifyMap rΦ hrΦ_mono
  -- Inverse map F.pow (Φ A) → Φ (E.pow A) via Φ.pres_pow A
  have hEx := hPΦ.2 (F.pow (Φ.mapObj A)) (F.memObj (Φ.mapObj A)) (F.mem (Φ.mapObj A)) (F.mem_mono _)
  let ψ := Classical.choose hEx
  have hψ_pb : ∃ v : F.Hom (F.memObj (Φ.mapObj A)) (Φ.mapObj (E.memObj A)),
      IsPullback F.toCat (F.mem (Φ.mapObj A)) v (prodMap F ψ (F.id (Φ.mapObj A))) rΦ :=
    (Classical.choose_spec hEx).1
  let v := Classical.choose hψ_pb
  have hv_pb : IsPullback F.toCat (F.mem (Φ.mapObj A)) v (prodMap F ψ (F.id (Φ.mapObj A))) rΦ :=
    Classical.choose_spec hψ_pb
  -- Show χ ∘ ψ = id (Φ (E.pow A))
  have hχψ : F.comp χ ψ = F.id (Φ.mapObj (E.pow A)) := by
    have hpb_id : IsPullback F.toCat rΦ (F.id (Φ.mapObj (E.memObj A)))
        (prodMap F (F.id (Φ.mapObj (E.pow A))) (F.id (Φ.mapObj A))) rΦ := by
      refine ⟨by rw [prodMap_id, F.comp_id, F.id_comp], ?_⟩
      intro Z q1 q2 hq
      rw [prodMap_id, F.comp_id] at hq
      refine ⟨q2, ⟨hq.symm, F.comp_id _⟩, fun w hw => by rw [← F.comp_id w]; exact hw.2⟩
    have hpb_comp : IsPullback F.toCat rΦ (F.comp u v)
        (prodMap F (F.comp χ ψ) (F.id (Φ.mapObj A))) rΦ := by
      refine ⟨?_, ?_⟩
      · rw [← F.id_comp (F.id (Φ.mapObj A)), ← prodMap_comp, ← F.comp_assoc,
          ← classify_comm' F rΦ hrΦ_mono, F.comp_assoc, hv_pb.1, ← F.comp_assoc]
      · intro Z q1 q2 hq
        have h1 : F.comp (F.comp q1 (prodMap F χ (F.id (Φ.mapObj A)))) (prodMap F ψ (F.id (Φ.mapObj A))) =
            F.comp q2 rΦ := by
          rw [F.comp_assoc, prodMap_comp, F.id_comp, hq]
        rcases hv_pb.2 _ q2 h1 with ⟨w1, ⟨hw1_1, hw1_2⟩, _⟩
        have h2 : F.comp q1 (F.pair (F.comp F.fst χ) F.snd) = F.comp w1 (F.mem (Φ.mapObj A)) := by
          rw [hw1_1]; dsimp only [prodMap]; rw [F.comp_id]
        let w := F.classify_pbLift rΦ hrΦ_mono q1 w1 h2
        have hw_r : F.comp w rΦ = q1 := F.classify_pbLift_fst rΦ hrΦ_mono q1 w1 h2
        have hw_uv : F.comp w (F.comp u v) = q2 := by
          apply hrΦ_mono
          rw [F.comp_assoc, F.comp_assoc, ← hv_pb.1, ← F.comp_assoc u, classify_comm' F rΦ hrΦ_mono,
            ← F.comp_assoc w, ← F.comp_assoc w, hw_r, F.comp_assoc, prodMap_comp, F.id_comp, hq]
        exact ⟨w, ⟨hw_r, hw_uv⟩, fun w' hw' => hrΦ_mono _ _ (hw'.1.trans hw_r.symm)⟩
    have hEx2 := hPΦ.2 (Φ.mapObj (E.pow A)) (Φ.mapObj (E.memObj A)) rΦ hrΦ_mono
    exact ((Classical.choose_spec hEx2).2 (F.comp χ ψ) ⟨F.comp u v, hpb_comp⟩).trans
      ((Classical.choose_spec hEx2).2 (F.id _) ⟨F.id _, hpb_id⟩).symm
  -- Show ψ ∘ χ = id (F.pow (Φ A))
  have hψχ : F.comp ψ χ = F.id (F.pow (Φ.mapObj A)) := by
    have hcl_id : F.id (F.pow (Φ.mapObj A)) = F.classify (F.mem (Φ.mapObj A)) (F.mem_mono _) := by
      have hid : F.pair F.fst F.snd = F.id (F.prod (F.pow (Φ.mapObj A)) (Φ.mapObj A)) := by
        rw [← F.id_comp F.fst, ← F.id_comp F.snd]; exact (F.pair_uniq (F.id _)).symm
      apply F.classify_uniq (F.mem (Φ.mapObj A)) (F.mem_mono _) (F.id _) (F.id _)
      · rw [F.id_comp, F.comp_id, hid, F.comp_id]
      · intro Z q1 q2 hq
        rw [F.comp_id, hid, F.comp_id] at hq
        exact ⟨q2, hq.symm⟩
    have hcl_comp : F.comp ψ χ = F.classify (F.mem (Φ.mapObj A)) (F.mem_mono _) := by
      apply F.classify_uniq (F.mem (Φ.mapObj A)) (F.mem_mono _) (F.comp ψ χ) (F.comp v u)
      · rw [F.comp_assoc, classify_comm' F rΦ hrΦ_mono, ← F.comp_assoc, ← hv_pb.1, F.comp_assoc, prodMap_comp, F.id_comp]
        dsimp only [prodMap]; rw [F.comp_id]
      · intro Z q1 q2 hq
        have h1 : F.comp (F.comp q1 (prodMap F ψ (F.id (Φ.mapObj A)))) (F.pair (F.comp F.fst χ) F.snd) =
            F.comp q2 (F.mem (Φ.mapObj A)) := by
          rw [F.comp_assoc]
          have h2 : F.comp (prodMap F ψ (F.id (Φ.mapObj A))) (F.pair (F.comp F.fst χ) F.snd) =
              F.pair (F.comp F.fst (F.comp ψ χ)) F.snd := by
            dsimp only [prodMap]; rw [pair_comp, ← F.comp_assoc, F.pair_fst, F.comp_assoc, F.pair_snd, F.comp_id]
          rw [h2, hq]
        let w1 := F.classify_pbLift rΦ hrΦ_mono _ q2 h1
        have hw1 := F.classify_pbLift_fst rΦ hrΦ_mono _ q2 h1
        rcases hv_pb.2 q1 w1 hw1.symm with ⟨w, ⟨hw_1, _⟩, _⟩
        exact ⟨w, hw_1⟩
    exact hcl_comp.trans hcl_id.symm
  -- Show u and v are mutual inverses
  have huv : F.comp u v = F.id (Φ.mapObj (E.memObj A)) := by
    apply hrΦ_mono
    rw [F.comp_assoc, ← hv_pb.1, ← F.comp_assoc, classify_comm' F rΦ hrΦ_mono, F.comp_assoc,
      prodMap_comp, hχψ, F.id_comp, prodMap_id, F.comp_id, F.id_comp]
  have hvu : F.comp v u = F.id (F.memObj (Φ.mapObj A)) := by
    apply F.mem_mono
    rw [F.comp_assoc, classify_comm' F rΦ hrΦ_mono, ← F.comp_assoc, ← hv_pb.1, F.comp_assoc,
      prodMap_comp, hψχ, F.id_comp, prodMap_id, F.comp_id, F.id_comp]
  exact ⟨⟨χ, ψ, hχψ, hψχ⟩, ⟨⟨u, v, huv, hvu⟩, classify_comm' F rΦ hrΦ_mono⟩⟩

private lemma logicalFunctor_pres_mono {E F : TauTopos} (Φ : LogicalFunctor E F)
    {A B : E.Obj} (m : E.Hom A B) (hm : IsMono E.toCat m) :
    IsMono F.toCat (Φ.mapHom m) := by
  -- In E, (id A, id A) is the pullback of (m, m)
  have hpbE : ∀ {Z : E.Obj} (q1 q2 : E.Hom Z A), E.comp q1 m = E.comp q2 m → q1 = q2 :=
    fun q1 q2 h => hm q1 q2 h
  let P := E.pb m m
  let p1 := E.pbFst m m
  let p2 := E.pbSnd m m
  have hp12 : p1 = p2 := hpbE p1 p2 (E.pbComm m m)
  let diagP : E.Hom A P := E.pbLift (E.id A) (E.id A) rfl
  have hdp1 : E.comp diagP p1 = E.id A := E.pbLift_fst (E.id A) (E.id A) rfl
  have hp1d : E.comp p1 diagP = E.id P := by
    apply E.pbLift_uniq
    · rw [E.comp_assoc, hdp1, E.comp_id, E.id_comp]
    · rw [E.comp_assoc, E.pbLift_snd, E.comp_id, E.id_comp, hp12]
  intro Z f g hfg
  rcases (Φ.pres_pb m m).2 f g hfg with ⟨u, ⟨hu1, hu2⟩, _⟩
  rw [← hu1, ← hu2, show E.pbFst m m = E.pbSnd m m from hp12]

private lemma logicalFunctor_pres_classify {E F : TauTopos} (Φ : LogicalFunctor E F)
    {X A R : E.Obj} (r : E.Hom R (E.prod X A)) (hr : IsMono E.toCat r) :
    F.comp (Φ.mapHom (E.classify r hr)) (logicalPowIso Φ A).1.hom =
    F.classify (F.comp (Φ.mapHom r) (logicalProdComp Φ X A))
      (mono_comp (logicalFunctor_pres_mono Φ r hr) (iso_hom_mono (logicalProdIso Φ X A))) := by
  let pPow := logicalPowIso Φ A
  rcases pPow.2 with ⟨mIso, hmIso⟩
  let rF := F.comp (Φ.mapHom r) (logicalProdComp Φ X A)
  have hrF : IsMono F.toCat rF :=
    mono_comp (logicalFunctor_pres_mono Φ r hr) (iso_hom_mono (logicalProdIso Φ X A))
  -- In E, construct the pullback P of (prodMap E (classify r hr) (id A)) and (mem A)
  let cE := prodMap E (E.classify r hr) (E.id A)
  let P := E.pb cE (E.mem A)
  have hcommE : E.comp r cE = E.comp (E.classifyMap r hr) (E.mem A) := (classify_comm' E r hr).symm
  let toP : E.Hom R P := E.pbLift r (E.classifyMap r hr) hcommE
  have hpb_comm' : E.comp (E.pbFst cE (E.mem A)) (E.pair (E.comp E.fst (E.classify r hr)) E.snd) =
      E.comp (E.pbSnd cE (E.mem A)) (E.mem A) := by
    have hcE : cE = E.pair (E.comp E.fst (E.classify r hr)) E.snd := congrArg (E.pair _) (E.comp_id _)
    rw [← hcE]
    exact E.pbComm cE (E.mem A)
  let fromP : E.Hom P R := E.classify_pbLift r hr (E.pbFst cE (E.mem A)) (E.pbSnd cE (E.mem A)) hpb_comm'
  have hfrom_to : E.comp fromP toP = E.id P := by
    apply E.pbLift_uniq
    · rw [E.comp_assoc, E.pbLift_fst, E.id_comp]
      exact E.classify_pbLift_fst r hr _ _ hpb_comm'
    · apply E.mem_mono A
      rw [E.comp_assoc, E.comp_assoc fromP, ← E.comp_assoc toP, E.pbLift_snd, classify_comm' E r hr,
        ← E.comp_assoc, E.classify_pbLift_fst r hr _ _ hpb_comm', E.id_comp]
      exact E.pbComm cE (E.mem A)
  have hto_from : E.comp toP fromP = E.id R := by
    apply hr
    rw [E.comp_assoc, E.classify_pbLift_fst r hr _ _ hpb_comm', E.pbLift_fst, E.id_comp]
  apply F.classify_uniq rF hrF (F.comp (Φ.mapHom (E.classify r hr)) pPow.1.hom)
    (F.comp (Φ.mapHom (E.classifyMap r hr)) mIso.hom)
  · rw [F.comp_assoc, hmIso, ← F.comp_assoc, ← F.comp_assoc, ← Φ.map_comp,
      classify_comm' E r hr, Φ.map_comp, F.comp_assoc, F.comp_assoc (Φ.mapHom r),
      ← F.comp_assoc (Φ.mapHom (prodMap E _ _)), logicalProdComp_natural,
      F.comp_assoc, ← F.comp_assoc (Φ.mapHom r), prodMap_comp, Φ.map_id, F.id_comp]
    dsimp only [rF]; congr 1
    exact congrArg (F.pair _) (F.comp_id _)
  · intro Z q1 q2 hq
    let q1E : F.Hom Z (Φ.mapObj (E.prod X A)) := F.comp q1 (logicalProdIso Φ X A).inv
    let q2E : F.Hom Z (Φ.mapObj (E.memObj A)) := F.comp q2 mIso.inv
    have hqE : F.comp q1E (Φ.mapHom cE) = F.comp q2E (Φ.mapHom (E.mem A)) := by
      apply iso_hom_mono (logicalProdIso Φ (E.pow A) A)
      apply prodMap_mono F (iso_hom_mono pPow.1) (mono_id F.toCat _)
      have hnat : F.comp (Φ.mapHom cE) (logicalProdIso Φ (E.pow A) A).hom =
          F.comp (logicalProdComp Φ X A) (prodMap F (Φ.mapHom (E.classify r hr)) (Φ.mapHom (E.id A))) :=
        logicalProdComp_natural Φ (E.classify r hr) (E.id A)
      have hinvX : F.comp (logicalProdIso Φ X A).inv (logicalProdComp Φ X A) = F.id _ :=
        (logicalProdIso Φ X A).inv_hom
      rw [F.comp_assoc, F.comp_assoc, ← F.comp_assoc (Φ.mapHom cE), hnat,
        F.comp_assoc (logicalProdComp Φ X A)]
      dsimp only [q1E]
      rw [F.comp_assoc q1, ← F.comp_assoc (logicalProdIso Φ X A).inv,
        hinvX, F.id_comp, prodMap_comp, Φ.map_id, F.id_comp]
      have hmem : F.comp (F.comp (Φ.mapHom (E.mem A)) (logicalProdIso Φ (E.pow A) A).hom)
          (prodMap F pPow.1.hom (F.id (Φ.mapObj A))) = F.comp mIso.hom (F.mem (Φ.mapObj A)) := hmIso.symm
      rw [F.comp_assoc q2E, F.comp_assoc q2E, hmem]
      dsimp only [q2E]
      rw [F.comp_assoc q2, ← F.comp_assoc mIso.inv, mIso.inv_hom, F.id_comp, ← hq]
      congr 1
      exact congrArg (F.pair _) (F.comp_id _)
    rcases (Φ.pres_pb cE (E.mem A)).2 q1E q2E hqE with ⟨u, ⟨hu1, _⟩, _⟩
    refine ⟨F.comp u (Φ.mapHom fromP), ?_⟩
    dsimp only [rF]
    have hinv : F.comp (logicalProdIso Φ X A).inv (logicalProdComp Φ X A) = F.id _ :=
      (logicalProdIso Φ X A).inv_hom
    rw [F.comp_assoc, ← F.comp_assoc (Φ.mapHom fromP), ← Φ.map_comp,
      E.classify_pbLift_fst r hr _ _ hpb_comm', ← F.comp_assoc, hu1,
      F.comp_assoc, hinv, F.comp_id]

private noncomputable def powIsoOfIso (F : TauTopos) {A1 A2 : F.Obj} (e : Iso F.toCat A1 A2) :
    { pIso : Iso F.toCat (F.pow A1) (F.pow A2) //
      ∃ (mIso : Iso F.toCat (F.memObj A1) (F.memObj A2)),
        F.comp mIso.hom (F.mem A2) = F.comp (F.mem A1) (prodMap F pIso.hom e.hom) } := by
  let r1 := F.comp (F.mem A1) (prodMap F (F.id (F.pow A1)) e.hom)
  have hr1 : IsMono F.toCat r1 := mono_comp (F.mem_mono A1) (prodMap_mono F (mono_id F.toCat _) (iso_hom_mono e))
  let χ1 := F.classify r1 hr1
  let u1 := F.classifyMap r1 hr1
  let r2 := F.comp (F.mem A2) (prodMap F (F.id (F.pow A2)) e.inv)
  have hr2 : IsMono F.toCat r2 := mono_comp (F.mem_mono A2) (prodMap_mono F (mono_id F.toCat _) (iso_hom_mono (iso_symm e)))
  let χ2 := F.classify r2 hr2
  let u2 := F.classifyMap r2 hr2
  have h12 : F.comp χ1 χ2 = F.id (F.pow A1) := by
    have hcl_id : F.id (F.pow A1) = F.classify (F.mem A1) (F.mem_mono A1) := by
      have hid : F.pair F.fst F.snd = F.id (F.prod (F.pow A1) A1) := by
        rw [← F.id_comp F.fst, ← F.id_comp F.snd]; exact (F.pair_uniq (F.id _)).symm
      apply F.classify_uniq (F.mem A1) (F.mem_mono A1) (F.id _) (F.id _)
      · rw [F.id_comp, F.comp_id, hid, F.comp_id]
      · intro Z q1 q2 hq; rw [F.comp_id, hid, F.comp_id] at hq; exact ⟨q2, hq.symm⟩
    have hcl : F.comp χ1 χ2 = F.classify (F.mem A1) (F.mem_mono A1) := by
      apply F.classify_uniq (F.mem A1) (F.mem_mono A1) (F.comp χ1 χ2) (F.comp u1 u2)
      · rw [F.comp_assoc, classify_comm' F r2 hr2, ← F.comp_assoc]
        dsimp only [r2]
        rw [← F.comp_assoc u1, classify_comm' F r1 hr1, F.comp_assoc, F.comp_assoc]
        dsimp only [r1]
        rw [F.comp_assoc, prodMap_comp, prodMap_comp, prodMap_comp]
        simp only [F.id_comp, F.comp_id, e.hom_inv]
        congr 1
        exact (by dsimp only [prodMap]; rw [F.comp_id] :
          prodMap F (F.comp χ1 χ2) (F.id A1) = F.pair (F.comp F.fst (F.comp χ1 χ2)) F.snd)
      · intro Z q1 q2 hq
        have hq1 : F.comp (F.comp q1 (prodMap F χ1 (F.id A1))) (F.pair (F.comp F.fst χ2) F.snd) =
            F.comp q2 (F.mem A1) := by
          rw [F.comp_assoc]
          have h2 : F.comp (prodMap F χ1 (F.id A1)) (F.pair (F.comp F.fst χ2) F.snd) =
              F.pair (F.comp F.fst (F.comp χ1 χ2)) F.snd := by
            dsimp only [prodMap]; rw [pair_comp, ← F.comp_assoc, F.pair_fst, F.comp_assoc, F.pair_snd, F.comp_id]
          rw [h2, hq]
        let v1 := F.classify_pbLift r2 hr2 _ q2 hq1
        have hv1 := F.classify_pbLift_fst r2 hr2 _ q2 hq1
        have hq2 : F.comp (F.comp q1 (prodMap F (F.id (F.pow A1)) e.hom)) (F.pair (F.comp F.fst χ1) F.snd) =
            F.comp v1 (F.mem A2) := by
          have hv1' := congrArg (fun w => F.comp w (prodMap F (F.id (F.pow A2)) e.hom)) hv1
          dsimp only [r2] at hv1'
          rw [F.comp_assoc, F.comp_assoc (F.mem A2), prodMap_comp, F.id_comp, e.inv_hom, prodMap_id, F.comp_id,
            F.comp_assoc, prodMap_comp, F.comp_id, F.id_comp] at hv1'
          rw [show F.comp v1 (F.mem A2) = F.comp q1 (prodMap F χ1 e.hom) from hv1', F.comp_assoc]
          congr 1
          dsimp only [prodMap]
          rw [pair_comp, ← F.comp_assoc, F.pair_fst, F.comp_id, F.pair_snd]
        let v2 := F.classify_pbLift r1 hr1 _ v1 hq2
        have hv2 := F.classify_pbLift_fst r1 hr1 _ v1 hq2
        refine ⟨v2, ?_⟩
        have hv2' := congrArg (fun w => F.comp w (prodMap F (F.id (F.pow A1)) e.inv)) hv2
        dsimp only [r1] at hv2'
        rw [F.comp_assoc, F.comp_assoc (F.mem A1), prodMap_comp, F.id_comp, e.hom_inv, prodMap_id, F.comp_id,
          F.comp_assoc, prodMap_comp, F.id_comp, e.hom_inv, prodMap_id, F.comp_id] at hv2'
        exact hv2'
    exact hcl.trans hcl_id.symm
  have h21 : F.comp χ2 χ1 = F.id (F.pow A2) := by
    have hcl_id : F.id (F.pow A2) = F.classify (F.mem A2) (F.mem_mono A2) := by
      have hid : F.pair F.fst F.snd = F.id (F.prod (F.pow A2) A2) := by
        rw [← F.id_comp F.fst, ← F.id_comp F.snd]; exact (F.pair_uniq (F.id _)).symm
      apply F.classify_uniq (F.mem A2) (F.mem_mono A2) (F.id _) (F.id _)
      · rw [F.id_comp, F.comp_id, hid, F.comp_id]
      · intro Z q1 q2 hq; rw [F.comp_id, hid, F.comp_id] at hq; exact ⟨q2, hq.symm⟩
    have hcl : F.comp χ2 χ1 = F.classify (F.mem A2) (F.mem_mono A2) := by
      apply F.classify_uniq (F.mem A2) (F.mem_mono A2) (F.comp χ2 χ1) (F.comp u2 u1)
      · rw [F.comp_assoc, classify_comm' F r1 hr1, ← F.comp_assoc]
        dsimp only [r1]
        rw [← F.comp_assoc u2, classify_comm' F r2 hr2, F.comp_assoc, F.comp_assoc]
        dsimp only [r2]
        rw [F.comp_assoc, prodMap_comp, prodMap_comp, prodMap_comp]
        simp only [F.id_comp, F.comp_id, e.inv_hom]
        congr 1
        exact (by dsimp only [prodMap]; rw [F.comp_id] :
          prodMap F (F.comp χ2 χ1) (F.id A2) = F.pair (F.comp F.fst (F.comp χ2 χ1)) F.snd)
      · intro Z q1 q2 hq
        have hq1 : F.comp (F.comp q1 (prodMap F χ2 (F.id A2))) (F.pair (F.comp F.fst χ1) F.snd) =
            F.comp q2 (F.mem A2) := by
          rw [F.comp_assoc]
          have h2 : F.comp (prodMap F χ2 (F.id A2)) (F.pair (F.comp F.fst χ1) F.snd) =
              F.pair (F.comp F.fst (F.comp χ2 χ1)) F.snd := by
            dsimp only [prodMap]; rw [pair_comp, ← F.comp_assoc, F.pair_fst, F.comp_assoc, F.pair_snd, F.comp_id]
          rw [h2, hq]
        let v1 := F.classify_pbLift r1 hr1 _ q2 hq1
        have hv1 := F.classify_pbLift_fst r1 hr1 _ q2 hq1
        have hq2 : F.comp (F.comp q1 (prodMap F (F.id (F.pow A2)) e.inv)) (F.pair (F.comp F.fst χ2) F.snd) =
            F.comp v1 (F.mem A1) := by
          have hv1' := congrArg (fun w => F.comp w (prodMap F (F.id (F.pow A1)) e.inv)) hv1
          dsimp only [r1] at hv1'
          rw [F.comp_assoc, F.comp_assoc (F.mem A1), prodMap_comp, F.id_comp, e.hom_inv, prodMap_id, F.comp_id,
            F.comp_assoc, prodMap_comp, F.comp_id, F.id_comp] at hv1'
          rw [show F.comp v1 (F.mem A1) = F.comp q1 (prodMap F χ2 e.inv) from hv1', F.comp_assoc]
          congr 1
          dsimp only [prodMap]
          rw [pair_comp, ← F.comp_assoc, F.pair_fst, F.comp_id, F.pair_snd]
        let v2 := F.classify_pbLift r2 hr2 _ v1 hq2
        have hv2 := F.classify_pbLift_fst r2 hr2 _ v1 hq2
        refine ⟨v2, ?_⟩
        have hv2' := congrArg (fun w => F.comp w (prodMap F (F.id (F.pow A2)) e.hom)) hv2
        dsimp only [r2] at hv2'
        rw [F.comp_assoc, F.comp_assoc (F.mem A2), prodMap_comp, F.id_comp, e.inv_hom, prodMap_id, F.comp_id,
          F.comp_assoc, prodMap_comp, F.id_comp, e.inv_hom, prodMap_id, F.comp_id] at hv2'
        exact hv2'
    exact hcl.trans hcl_id.symm
  have hu12 : F.comp u1 u2 = F.id (F.memObj A1) := by
    apply F.mem_mono A1
    rw [F.comp_assoc, classify_comm' F r2 hr2, ← F.comp_assoc]
    dsimp only [r2]
    rw [← F.comp_assoc u1, classify_comm' F r1 hr1, F.comp_assoc, F.comp_assoc]
    dsimp only [r1]
    rw [F.comp_assoc, prodMap_comp, prodMap_comp, prodMap_comp]
    simp only [F.id_comp, F.comp_id, e.hom_inv]
    rw [show F.comp (F.classify r1 hr1) (F.classify r2 hr2) = F.id (F.pow A1) from h12, prodMap_id, F.comp_id]
  have hu21 : F.comp u2 u1 = F.id (F.memObj A2) := by
    apply F.mem_mono A2
    rw [F.comp_assoc, classify_comm' F r1 hr1, ← F.comp_assoc]
    dsimp only [r1]
    rw [← F.comp_assoc u2, classify_comm' F r2 hr2, F.comp_assoc, F.comp_assoc]
    dsimp only [r2]
    rw [F.comp_assoc, prodMap_comp, prodMap_comp, prodMap_comp]
    simp only [F.id_comp, F.comp_id, e.inv_hom]
    rw [show F.comp (F.classify r2 hr2) (F.classify r1 hr1) = F.id (F.pow A2) from h21, prodMap_id, F.comp_id]
  refine ⟨⟨χ1, χ2, h12, h21⟩, ⟨⟨u1, u2, hu12, hu21⟩, ?_⟩⟩
  rw [classify_comm' F r1 hr1]
  dsimp only [r1]
  rw [F.comp_assoc, prodMap_comp, F.id_comp, F.comp_id]

private lemma powIso_uniq (F : TauTopos) {A1 A2 : F.Obj} (e : Iso F.toCat A1 A2)
    (p1 p2 : Iso F.toCat (F.pow A1) (F.pow A2))
    (h1 : ∃ u : Iso F.toCat (F.memObj A1) (F.memObj A2),
      F.comp u.hom (F.mem A2) = F.comp (F.mem A1) (prodMap F p1.hom e.hom))
    (h2 : ∃ u : Iso F.toCat (F.memObj A1) (F.memObj A2),
      F.comp u.hom (F.mem A2) = F.comp (F.mem A1) (prodMap F p2.hom e.hom)) :
    p1.hom = p2.hom := by
  let r := F.comp (F.mem A1) (prodMap F (F.id (F.pow A1)) e.hom)
  have hr : IsMono F.toCat r := mono_comp (F.mem_mono A1) (prodMap_mono F (mono_id F.toCat _) (iso_hom_mono e))
  have hcl : ∀ (p : Iso F.toCat (F.pow A1) (F.pow A2))
      (u : Iso F.toCat (F.memObj A1) (F.memObj A2)),
      F.comp u.hom (F.mem A2) = F.comp (F.mem A1) (prodMap F p.hom e.hom) →
      p.hom = F.classify r hr := by
    intro p u hu
    apply F.classify_uniq r hr p.hom u.hom
    · rw [hu]; dsimp only [r]; rw [F.comp_assoc]; congr 1
      dsimp only [prodMap]
      rw [pair_comp, ← F.comp_assoc, F.pair_fst, F.comp_assoc, F.id_comp, F.pair_snd]
    · intro Z q1 q2 hq
      have hq' : F.comp q1 (prodMap F p.hom (F.id A2)) = F.comp q2 (F.mem A2) := by
        dsimp only [prodMap]; rw [F.comp_id]; exact hq
      refine ⟨F.comp q2 u.inv, ?_⟩
      apply prodMap_mono F (iso_hom_mono p) (mono_id F.toCat _)
      rw [F.comp_assoc, F.comp_assoc, hq']
      dsimp only [r]
      rw [F.comp_assoc, prodMap_comp, F.id_comp, F.comp_id, ← hu, ← F.comp_assoc u.inv, u.inv_hom, F.id_comp]
  rcases h1 with ⟨u1, hu1⟩
  rcases h2 with ⟨u2, hu2⟩
  exact (hcl p1 u1 hu1).trans (hcl p2 u2 hu2).symm

private lemma logicalFunctor_pres_exp (E F : TauTopos) (Φ : LogicalFunctor E F)
    (A B Eab : E.Obj) (ev : E.Hom (E.prod Eab A) B)
    (hExp : IsExponential E.toCat E.prod (prodMap E) A B Eab ev) :
    ∃ (pIso : Iso F.toCat (Φ.mapObj (E.prod Eab A)) (F.prod (Φ.mapObj Eab) (Φ.mapObj A))),
      pIso.hom = logicalProdComp Φ Eab A ∧
      IsExponential F.toCat F.prod (prodMap F)
        (Φ.mapObj A) (Φ.mapObj B) (Φ.mapObj Eab) (F.comp pIso.inv (Φ.mapHom ev)) := by
  let pIso := logicalProdIso Φ Eab A
  refine ⟨pIso, rfl, ?_⟩
  let eE := expIsoOfIsExp (prodMap_id E) (prodMap_comp E) hExp (exp_isExponential E A B)
  have heE_ev : E.comp (prodMap E eE.hom (E.id A)) (expEv E A B) = ev :=
    (Classical.choose_spec (exp_isExponential E A B Eab ev)).1
  let pAB := logicalProdIso Φ A B
  let powB := logicalPowIso Φ B
  let powA := logicalPowIso Φ A
  let powAB1 := logicalPowIso Φ (E.prod A B)
  let powAB2 := powIsoOfIso F pAB
  let powAB : Iso F.toCat (Φ.mapObj (E.pow (E.prod A B))) (F.pow (F.prod (Φ.mapObj A) (Φ.mapObj B))) :=
    iso_trans powAB1.1 powAB2.1
  -- 2a. Φ preserves singHom
  have hsing : F.comp (Φ.mapHom (singHom E B)) powB.1.hom = singHom F (Φ.mapObj B) := by
    have h1 := logicalFunctor_pres_classify Φ (diagHom E B) (diagHom_mono E B)
    have hdiag : F.comp (Φ.mapHom (diagHom E B)) (logicalProdComp Φ B B) = diagHom F (Φ.mapObj B) := by
      dsimp only [diagHom, logicalProdComp]
      rw [pair_comp, ← Φ.map_comp, E.pair_fst, ← Φ.map_comp, E.pair_snd, Φ.map_id]
    dsimp only [singHom, powB]
    rw [h1]
    apply F.classify_uniq (diagHom F (Φ.mapObj B)) (diagHom_mono F (Φ.mapObj B)) _
      (F.classifyMap (F.comp (Φ.mapHom (diagHom E B)) (logicalProdComp Φ B B))
        (mono_comp (logicalFunctor_pres_mono Φ _ (diagHom_mono E B)) (iso_hom_mono (logicalProdIso Φ B B))))
    · rw [← hdiag]; exact F.classify_comm _ _
    · intro Z q1 q2 hq
      let v := F.classify_pbLift _ _ q1 q2 hq
      have hv := F.classify_pbLift_fst _ _ q1 q2 hq
      exact ⟨v, by rw [← hdiag]; exact hv⟩
  -- 2b. Φ preserves allAHom
  let tIso : Iso F.toCat (Φ.mapObj E.term) F.term :=
    ⟨F.termHom _, Classical.choose (Φ.pres_term F.term),
      by
        have h1 := Classical.choose_spec (Φ.pres_term (Φ.mapObj E.term))
        exact (h1 _).trans (h1 (F.id _)).symm,
      (F.termHom_uniq _).trans (F.termHom_uniq _).symm⟩
  have hallA : F.comp (Φ.mapHom (allAHom E A)) powA.1.hom = F.comp tIso.hom (allAHom F (Φ.mapObj A)) := by
    have h1 := logicalFunctor_pres_classify Φ (E.id (E.prod E.term A)) (mono_id E.toCat _)
    dsimp only [allAHom, powA]
    rw [h1]
    let r1 := F.comp (Φ.mapHom (E.id (E.prod E.term A))) (logicalProdComp Φ E.term A)
    have hr1 : IsMono F.toCat r1 :=
      mono_comp (logicalFunctor_pres_mono Φ _ (mono_id E.toCat _)) (iso_hom_mono (logicalProdIso Φ E.term A))
    apply (F.classify_uniq r1 hr1 (F.comp tIso.hom (allAHom F (Φ.mapObj A)))
      (F.comp (F.comp r1 (prodMap F tIso.hom (F.id (Φ.mapObj A))))
        (F.classifyMap (F.id (F.prod F.term (Φ.mapObj A))) (mono_id F.toCat _))) ?_ ?_).symm
    · rw [F.comp_assoc, F.classify_comm, F.id_comp, F.comp_assoc]
      congr 1
      dsimp only [prodMap]
      rw [pair_comp, ← F.comp_assoc, F.pair_fst, F.comp_assoc, F.pair_snd, F.comp_id]
      rfl
    · intro Z q1 _ _
      refine ⟨F.comp q1 (logicalProdIso Φ E.term A).inv, ?_⟩
      dsimp only [r1]
      have hinv : F.comp (logicalProdIso Φ E.term A).inv (logicalProdComp Φ E.term A) = F.id _ :=
        (logicalProdIso Φ E.term A).inv_hom
      rw [Φ.map_id, F.id_comp, F.comp_assoc, hinv, F.comp_id]
  -- 2c. Φ preserves evRel:
  let pPABA := logicalProdIso Φ (E.pow (E.prod A B)) A
  have hevRel : F.comp (F.comp pPABA.inv (Φ.mapHom (evRel E A B))) powB.1.hom =
      F.comp (prodMap F powAB.hom (F.id (Φ.mapObj A))) (evRel F (Φ.mapObj A) (Φ.mapObj B)) := by
    rcases powAB1.2 with ⟨mAB1, hmAB1⟩
    rcases powAB2.2 with ⟨mAB2, hmAB2⟩
    let mAB : Iso F.toCat (Φ.mapObj (E.memObj (E.prod A B))) (F.memObj (F.prod (Φ.mapObj A) (Φ.mapObj B))) :=
      iso_trans mAB1 mAB2
    have hmAB : F.comp mAB.hom (F.mem (F.prod (Φ.mapObj A) (Φ.mapObj B))) =
        F.comp (F.comp (Φ.mapHom (E.mem (E.prod A B))) (logicalProdComp Φ (E.pow (E.prod A B)) (E.prod A B)))
          (prodMap F powAB.hom pAB.hom) := by
      dsimp only [mAB, powAB, iso_trans]
      rw [F.comp_assoc, hmAB2, ← F.comp_assoc, hmAB1, F.comp_assoc, prodMap_comp, F.id_comp]
    -- Show both sides classify the same mono into (Φ(P(A×B)) × ΦA) × ΦB
    let rE := E.comp (E.mem (E.prod A B)) (assocL E (E.pow (E.prod A B)) A B)
    have hrE : IsMono E.toCat rE := mono_comp (E.mem_mono _) (assocL_mono E _ A B)
    have hclE := logicalFunctor_pres_classify Φ rE hrE
    let rF1 := F.comp (Φ.mapHom rE) (logicalProdComp Φ (E.prod (E.pow (E.prod A B)) A) B)
    have hrF1 : IsMono F.toCat rF1 :=
      mono_comp (logicalFunctor_pres_mono Φ rE hrE) (iso_hom_mono (logicalProdIso Φ _ B))
    let rF2 := F.comp rF1 (prodMap F pPABA.hom (F.id (Φ.mapObj B)))
    have hrF2 : IsMono F.toCat rF2 := mono_comp hrF1 (prodMap_mono F (iso_hom_mono pPABA) (mono_id F.toCat _))
    -- Show rF2 = mAB.hom ∘ mem (ΦA × ΦB) ∘ assocL ∘ (powAB.inv × id × id)
    have hrF2_eq : F.comp rF2 (prodMap F (prodMap F powAB.hom (F.id (Φ.mapObj A))) (F.id (Φ.mapObj B))) =
        F.comp mAB.hom (F.comp (F.mem (F.prod (Φ.mapObj A) (Φ.mapObj B)))
          (assocL F (F.pow (F.prod (Φ.mapObj A) (Φ.mapObj B))) (Φ.mapObj A) (Φ.mapObj B))) := by
      rw [← F.comp_assoc, hmAB, F.comp_assoc]
      dsimp only [rF2, rF1, rE, assocL, pPABA, pAB, logicalProdIso, logicalProdComp, prodMap]
      rw [Φ.map_comp, F.comp_assoc, F.comp_assoc, F.comp_assoc, F.comp_assoc]
      congr 1
      have hpf : ∀ {X Y Z W} (f : F.Hom X Y) (g : F.Hom X Z) (h : F.Hom Y W),
          F.comp (F.pair f g) (F.comp F.fst h) = F.comp f h := fun f g h => by
        rw [← F.comp_assoc, F.pair_fst]
      have hps : ∀ {X Y Z W} (f : F.Hom X Y) (g : F.Hom X Z) (h : F.Hom Z W),
          F.comp (F.pair f g) (F.comp F.snd h) = F.comp g h := fun f g h => by
        rw [← F.comp_assoc, F.pair_snd]
      rw [pair_eq_iff]
      constructor
      · rw [pair_eq_iff]
        constructor
        · simp only [F.comp_assoc, F.pair_fst, hpf, F.comp_id]
          rw [← F.comp_assoc, ← Φ.map_comp, E.pair_fst, ← F.comp_assoc, ← Φ.map_comp, E.pair_fst]
        · simp only [F.comp_assoc, F.pair_fst, F.pair_snd, hpf, hps, F.comp_id, ← Φ.map_comp]
          rw [← E.comp_assoc, E.pair_fst, E.pair_snd]
      · simp only [F.comp_assoc, F.pair_snd, hps, F.comp_id, ← Φ.map_comp, E.pair_snd]
    -- Both LHS and RHS classify rF2!
    have hLHS : F.comp (F.comp pPABA.inv (Φ.mapHom (evRel E A B))) powB.1.hom = F.classify rF2 hrF2 := by
      dsimp only [evRel, powB]
      rw [F.comp_assoc, hclE]
      apply F.classify_uniq rF2 hrF2 _ (F.classifyMap rF1 hrF1)
      · rw [F.classify_comm]
        dsimp only [rF2, prodMap]
        rw [pair_eq_iff]
        constructor
        · simp only [F.comp_assoc, F.pair_fst, F.comp_id]
          rw [← F.comp_assoc (F.pair _ _), F.pair_fst, F.comp_assoc F.fst, ← F.comp_assoc pPABA.hom,
            pPABA.hom_inv, F.id_comp, ← F.comp_assoc]
        · simp only [F.comp_assoc, F.pair_snd, F.comp_id]
      · intro Z q1 q2 hq
        have hq' : F.comp (F.comp q1 (prodMap F pPABA.inv (F.id (Φ.mapObj B))))
            (F.pair (F.comp F.fst (F.classify rF1 hrF1)) F.snd) = F.comp q2 (F.mem (Φ.mapObj B)) := by
          rw [F.comp_assoc]; dsimp only [prodMap]
          rw [pair_comp, ← F.comp_assoc, F.pair_fst, F.comp_assoc, F.pair_snd, F.comp_id, hq]
        let v := F.classify_pbLift rF1 hrF1 _ q2 hq'
        have hv := F.classify_pbLift_fst rF1 hrF1 _ q2 hq'
        refine ⟨v, ?_⟩
        dsimp only [rF2]
        rw [← F.comp_assoc, hv, F.comp_assoc, prodMap_comp, pPABA.inv_hom, F.id_comp, prodMap_id, F.comp_id]
    have hRHS : F.comp (prodMap F powAB.hom (F.id (Φ.mapObj A))) (evRel F (Φ.mapObj A) (Φ.mapObj B)) =
        F.classify rF2 hrF2 := by
      let rF_std := F.comp (F.mem (F.prod (Φ.mapObj A) (Φ.mapObj B)))
        (assocL F (F.pow (F.prod (Φ.mapObj A) (Φ.mapObj B))) (Φ.mapObj A) (Φ.mapObj B))
      have hrF_std : IsMono F.toCat rF_std := mono_comp (F.mem_mono _) (assocL_mono F _ _ _)
      have hpm : F.comp (prodMap F (prodMap F powAB.hom (F.id (Φ.mapObj A))) (F.id (Φ.mapObj B)))
          (F.pair (F.comp F.fst (evRel F (Φ.mapObj A) (Φ.mapObj B))) F.snd) =
          F.pair (F.comp F.fst (F.comp (prodMap F powAB.hom (F.id (Φ.mapObj A))) (evRel F (Φ.mapObj A) (Φ.mapObj B)))) F.snd := by
        rw [pair_eq_iff]
        constructor
        · rw [F.comp_assoc, F.pair_fst, ← F.comp_assoc]
          change F.comp (F.comp (F.pair (F.comp F.fst (prodMap F powAB.hom (F.id (Φ.mapObj A)))) (F.comp F.snd (F.id (Φ.mapObj B)))) F.fst) _ = _
          rw [F.pair_fst, F.comp_assoc, F.pair_fst]
        · rw [F.comp_assoc, F.pair_snd]
          change F.comp (F.pair (F.comp F.fst (prodMap F powAB.hom (F.id (Φ.mapObj A)))) (F.comp F.snd (F.id (Φ.mapObj B)))) F.snd = _
          rw [F.pair_snd, F.comp_id, F.pair_snd]
      apply F.classify_uniq rF2 hrF2 _ (F.comp mAB.hom (F.classifyMap rF_std hrF_std))
      · rw [F.comp_assoc, F.classify_comm, ← F.comp_assoc, ← hrF2_eq, F.comp_assoc]
        congr 1
      · intro Z q1 q2 hq
        have hq' : F.comp (F.comp q1 (prodMap F (prodMap F powAB.hom (F.id (Φ.mapObj A))) (F.id (Φ.mapObj B))))
            (F.pair (F.comp F.fst (evRel F (Φ.mapObj A) (Φ.mapObj B))) F.snd) =
            F.comp q2 (F.mem (Φ.mapObj B)) := by
          rw [F.comp_assoc, hpm, hq]
        let v := F.classify_pbLift rF_std hrF_std _ q2 hq'
        have hv := F.classify_pbLift_fst rF_std hrF_std _ q2 hq'
        refine ⟨F.comp v mAB.inv, ?_⟩
        apply prodMap_mono F (prodMap_mono F (iso_hom_mono powAB) (mono_id F.toCat _)) (mono_id F.toCat _)
        rw [F.comp_assoc, hrF2_eq, ← F.comp_assoc, F.comp_assoc v, mAB.inv_hom, F.comp_id, hv]
    exact hLHS.trans hRHS.symm
  -- 2d. Φ(expU E A B) ≅ expU F (ΦA) (ΦB) compatibly with u1 and u2
  have huE_pb := Φ.pres_pb (evRel E A B) (singHom E B)
  have hU_comm1 : F.comp (F.comp (Φ.mapHom (E.pbFst (evRel E A B) (singHom E B)))
      (F.comp pPABA.hom (prodMap F powAB.hom (F.id (Φ.mapObj A))))) (evRel F (Φ.mapObj A) (Φ.mapObj B)) =
      F.comp (Φ.mapHom (E.pbSnd (evRel E A B) (singHom E B))) (singHom F (Φ.mapObj B)) := by
    rw [F.comp_assoc, F.comp_assoc, ← hevRel, ← F.comp_assoc pPABA.hom, ← F.comp_assoc pPABA.hom,
      pPABA.hom_inv, F.id_comp, ← F.comp_assoc, ← Φ.map_comp, E.pbComm, Φ.map_comp, F.comp_assoc, hsing]
  let toUF : F.Hom (Φ.mapObj (expU E A B)) (expU F (Φ.mapObj A) (Φ.mapObj B)) :=
    F.pbLift _ _ hU_comm1
  have hU_comm2 : F.comp (F.comp (F.pbFst (evRel F (Φ.mapObj A) (Φ.mapObj B)) (singHom F (Φ.mapObj B)))
      (F.comp (prodMap F powAB.inv (F.id (Φ.mapObj A))) pPABA.inv)) (Φ.mapHom (evRel E A B)) =
      F.comp (F.pbSnd (evRel F (Φ.mapObj A) (Φ.mapObj B)) (singHom F (Φ.mapObj B))) (Φ.mapHom (singHom E B)) := by
    apply iso_hom_mono powB.1
    rw [F.comp_assoc, F.comp_assoc, F.comp_assoc (prodMap F powAB.inv _), ← F.comp_assoc pPABA.inv, hevRel,
      ← F.comp_assoc (prodMap F powAB.inv _), prodMap_comp, powAB.inv_hom, F.id_comp, prodMap_id, F.id_comp,
      F.pbComm, F.comp_assoc, hsing]
  let fromUF : F.Hom (expU F (Φ.mapObj A) (Φ.mapObj B)) (Φ.mapObj (expU E A B)) :=
    Classical.choose (huE_pb.2 _ _ hU_comm2)
  have hfromUF : F.comp fromUF (Φ.mapHom (E.pbFst (evRel E A B) (singHom E B))) =
      F.comp (F.pbFst (evRel F (Φ.mapObj A) (Φ.mapObj B)) (singHom F (Φ.mapObj B)))
        (F.comp (prodMap F powAB.inv (F.id (Φ.mapObj A))) pPABA.inv) ∧
      F.comp fromUF (Φ.mapHom (E.pbSnd (evRel E A B) (singHom E B))) =
      F.pbSnd (evRel F (Φ.mapObj A) (Φ.mapObj B)) (singHom F (Φ.mapObj B)) :=
    (Classical.choose_spec (huE_pb.2 _ _ hU_comm2)).1
  -- 2e. Φ preserves expChiU up to powAB and powA.1
  have hchiU : F.comp (Φ.mapHom (expChiU E A B)) powA.1.hom =
      F.comp powAB.hom (expChiU F (Φ.mapObj A) (Φ.mapObj B)) := by
    have hcl := logicalFunctor_pres_classify Φ (E.pbFst (evRel E A B) (singHom E B))
      (pbFst_mono E _ _ (singHom_mono E B))
    dsimp only [expChiU, powA]
    rw [hcl]
    let r1 := F.comp (Φ.mapHom (E.pbFst (evRel E A B) (singHom E B))) (logicalProdComp Φ (E.pow (E.prod A B)) A)
    have hr1 : IsMono F.toCat r1 :=
      mono_comp (logicalFunctor_pres_mono Φ _ (pbFst_mono E _ _ (singHom_mono E B))) (iso_hom_mono pPABA)
    let uF1 := F.pbFst (evRel F (Φ.mapObj A) (Φ.mapObj B)) (singHom F (Φ.mapObj B))
    have huF1 : IsMono F.toCat uF1 := pbFst_mono F _ _ (singHom_mono F _)
    apply (F.classify_uniq r1 hr1 (F.comp powAB.hom (expChiU F (Φ.mapObj A) (Φ.mapObj B)))
      (F.comp toUF (F.classifyMap uF1 huF1)) ?_ ?_).symm
    · rw [F.comp_assoc, F.classify_comm, ← F.comp_assoc]
      have hto : F.comp toUF uF1 = F.comp r1 (prodMap F powAB.hom (F.id (Φ.mapObj A))) :=
        (F.pbLift_fst _ _ hU_comm1).trans (F.comp_assoc _ _ _).symm
      rw [hto, F.comp_assoc]
      congr 1
      dsimp only [prodMap]
      rw [pair_comp, ← F.comp_assoc, F.pair_fst, F.comp_assoc, F.pair_snd, F.comp_id]
      rfl
    · intro Z q1 q2 hq
      have hq' : F.comp (F.comp q1 (prodMap F powAB.hom (F.id (Φ.mapObj A))))
          (F.pair (F.comp F.fst (expChiU F (Φ.mapObj A) (Φ.mapObj B))) F.snd) = F.comp q2 (F.mem (Φ.mapObj A)) := by
        rw [F.comp_assoc]; dsimp only [prodMap]
        rw [pair_comp, ← F.comp_assoc, F.pair_fst, F.comp_assoc, F.pair_snd, F.comp_id, hq]
      let v := F.classify_pbLift uF1 huF1 _ q2 hq'
      have hv : F.comp v uF1 = F.comp q1 (prodMap F powAB.hom (F.id (Φ.mapObj A))) :=
        F.classify_pbLift_fst uF1 huF1 _ q2 hq'
      refine ⟨F.comp v fromUF, ?_⟩
      dsimp only [r1]
      rw [F.comp_assoc, ← F.comp_assoc fromUF, hfromUF.1,
        F.comp_assoc (F.pbFst (evRel F (Φ.mapObj A) (Φ.mapObj B)) (singHom F (Φ.mapObj B))),
        ← F.comp_assoc v uF1, hv,
        F.comp_assoc, F.comp_assoc, ← F.comp_assoc (prodMap F powAB.hom _), prodMap_comp,
        powAB.hom_inv, F.id_comp, prodMap_id, F.id_comp]
      have hinv : F.comp pPABA.inv (logicalProdComp Φ (E.pow (E.prod A B)) A) = F.id _ := pPABA.inv_hom
      rw [hinv, F.comp_id]
  -- 2f. Φ(expObj E A B) ≅ expObj F (ΦA) (ΦB) compatibly with expIncl and expEv
  have hE_pb := Φ.pres_pb (expChiU E A B) (allAHom E A)
  have hE_comm1 : F.comp (F.comp (Φ.mapHom (expIncl E A B)) powAB.hom) (expChiU F (Φ.mapObj A) (Φ.mapObj B)) =
      F.comp (F.comp (Φ.mapHom (E.pbSnd (expChiU E A B) (allAHom E A))) tIso.hom) (allAHom F (Φ.mapObj A)) := by
    dsimp only [expIncl, expObj]
    rw [F.comp_assoc, ← hchiU, ← F.comp_assoc, ← Φ.map_comp, E.pbComm, Φ.map_comp, F.comp_assoc, hallA, F.comp_assoc]
  let toEF : F.Hom (Φ.mapObj (expObj E A B)) (expObj F (Φ.mapObj A) (Φ.mapObj B)) :=
    F.pbLift _ _ hE_comm1
  have hE_comm2 : F.comp (F.comp (expIncl F (Φ.mapObj A) (Φ.mapObj B)) powAB.inv) (Φ.mapHom (expChiU E A B)) =
      F.comp (F.comp (F.pbSnd (expChiU F (Φ.mapObj A) (Φ.mapObj B)) (allAHom F (Φ.mapObj A))) tIso.inv)
        (Φ.mapHom (allAHom E A)) := by
    apply iso_hom_mono powA.1
    dsimp only [expIncl, expObj]
    rw [F.comp_assoc, F.comp_assoc, hchiU, ← F.comp_assoc powAB.inv, powAB.inv_hom, F.id_comp,
      F.pbComm, F.comp_assoc, F.comp_assoc, hallA, ← F.comp_assoc tIso.inv, tIso.inv_hom, F.id_comp]
  let fromEF : F.Hom (expObj F (Φ.mapObj A) (Φ.mapObj B)) (Φ.mapObj (expObj E A B)) :=
    Classical.choose (hE_pb.2 _ _ hE_comm2)
  have hfromEF : F.comp fromEF (Φ.mapHom (expIncl E A B)) =
      F.comp (expIncl F (Φ.mapObj A) (Φ.mapObj B)) powAB.inv ∧
      F.comp fromEF (Φ.mapHom (E.pbSnd (expChiU E A B) (allAHom E A))) =
      F.comp (F.pbSnd (expChiU F (Φ.mapObj A) (Φ.mapObj B)) (allAHom F (Φ.mapObj A))) tIso.inv :=
    (Classical.choose_spec (hE_pb.2 _ _ hE_comm2)).1
  have hto_fromE : F.comp toEF fromEF = F.id (Φ.mapObj (expObj E A B)) := by
    apply logicalFunctor_pres_mono Φ (expIncl E A B) (expIncl_mono E A B)
    have hto : F.comp toEF (expIncl F (Φ.mapObj A) (Φ.mapObj B)) = F.comp (Φ.mapHom (expIncl E A B)) powAB.hom :=
      F.pbLift_fst _ _ hE_comm1
    rw [F.comp_assoc, hfromEF.1, ← F.comp_assoc, hto, F.comp_assoc, powAB.hom_inv, F.comp_id, F.id_comp]
  have hfrom_toE : F.comp fromEF toEF = F.id (expObj F (Φ.mapObj A) (Φ.mapObj B)) := by
    apply expIncl_mono F (Φ.mapObj A) (Φ.mapObj B)
    have hto : F.comp toEF (expIncl F (Φ.mapObj A) (Φ.mapObj B)) = F.comp (Φ.mapHom (expIncl E A B)) powAB.hom :=
      F.pbLift_fst _ _ hE_comm1
    rw [F.comp_assoc, hto, ← F.comp_assoc, hfromEF.1, F.comp_assoc, powAB.inv_hom, F.comp_id, F.id_comp]
  let isoExp : Iso F.toCat (expObj F (Φ.mapObj A) (Φ.mapObj B)) (Φ.mapObj Eab) :=
    iso_trans ⟨fromEF, toEF, hfrom_toE, hto_fromE⟩
      ⟨Φ.mapHom eE.inv, Φ.mapHom eE.hom,
        by rw [← Φ.map_comp, eE.inv_hom, Φ.map_id],
        by rw [← Φ.map_comp, eE.hom_inv, Φ.map_id]⟩
  -- Show isoExp.inv intertwines ev with expEv F (ΦA) (ΦB)
  have hev_eq : F.comp (prodMap F isoExp.inv (F.id (Φ.mapObj A))) (expEv F (Φ.mapObj A) (Φ.mapObj B)) =
      F.comp pIso.inv (Φ.mapHom ev) := by
    apply singHom_mono F (Φ.mapObj B)
    rw [F.comp_assoc, expEv_sing, ← F.comp_assoc, prodMap_comp, F.id_comp]
    dsimp only [isoExp, iso_trans]
    have htoEF_incl : F.comp toEF (expIncl F (Φ.mapObj A) (Φ.mapObj B)) =
        F.comp (Φ.mapHom (expIncl E A B)) powAB.hom := F.pbLift_fst _ _ hE_comm1
    rw [F.comp_assoc, htoEF_incl]
    have hnat : F.comp (prodMap F (Φ.mapHom eE.hom) (F.id (Φ.mapObj A))) (logicalProdIso Φ (expObj E A B) A).inv =
        F.comp pIso.inv (Φ.mapHom (prodMap E eE.hom (E.id A))) := by
      apply iso_hom_mono (logicalProdIso Φ (expObj E A B) A)
      rw [F.comp_assoc, (logicalProdIso Φ (expObj E A B) A).inv_hom, F.comp_id, F.comp_assoc]
      change prodMap F (Φ.mapHom eE.hom) (F.id (Φ.mapObj A)) =
        F.comp pIso.inv (F.comp (Φ.mapHom (prodMap E eE.hom (E.id A))) (logicalProdComp Φ (expObj E A B) A))
      rw [logicalProdComp_natural, Φ.map_id, ← F.comp_assoc]
      have hinv : F.comp pIso.inv (logicalProdComp Φ Eab A) = F.id _ := pIso.inv_hom
      rw [hinv, F.id_comp]
    have hnat2 : F.comp (prodMap F (Φ.mapHom eE.hom) (F.id (Φ.mapObj A)))
        (F.comp (logicalProdIso Φ (expObj E A B) A).inv (Φ.mapHom (expEv E A B))) =
        F.comp pIso.inv (Φ.mapHom ev) := by
      rw [← F.comp_assoc, hnat, F.comp_assoc, ← Φ.map_comp, heE_ev]
    have hnat3 : F.comp (prodMap F (Φ.mapHom (expIncl E A B)) (F.id (Φ.mapObj A)))
        (F.comp pPABA.inv (Φ.mapHom (evRel E A B))) =
        F.comp (logicalProdIso Φ (expObj E A B) A).inv
          (Φ.mapHom (E.comp (prodMap E (expIncl E A B) (E.id A)) (evRel E A B))) := by
      rw [Φ.map_comp, ← F.comp_assoc, ← F.comp_assoc]
      congr 1
      apply iso_hom_mono pPABA
      rw [F.comp_assoc, pPABA.inv_hom, F.comp_id, F.comp_assoc]
      change prodMap F (Φ.mapHom (expIncl E A B)) (F.id (Φ.mapObj A)) =
        F.comp (logicalProdIso Φ (expObj E A B) A).inv
          (F.comp (Φ.mapHom (prodMap E (expIncl E A B) (E.id A))) (logicalProdComp Φ (E.pow (E.prod A B)) A))
      rw [logicalProdComp_natural, Φ.map_id, ← F.comp_assoc]
      have hinv : F.comp (logicalProdIso Φ (expObj E A B) A).inv (logicalProdComp Φ (expObj E A B) A) =
          F.id _ := (logicalProdIso Φ (expObj E A B) A).inv_hom
      rw [hinv, F.id_comp]
    have hstep1 : F.comp (prodMap F (F.comp (Φ.mapHom eE.hom) (F.comp (Φ.mapHom (expIncl E A B)) powAB.hom)) (F.id (Φ.mapObj A)))
        (evRel F (Φ.mapObj A) (Φ.mapObj B)) =
        F.comp (prodMap F (Φ.mapHom eE.hom) (F.id (Φ.mapObj A)))
          (F.comp (prodMap F (Φ.mapHom (expIncl E A B)) (F.id (Φ.mapObj A)))
            (F.comp (prodMap F powAB.hom (F.id (Φ.mapObj A))) (evRel F (Φ.mapObj A) (Φ.mapObj B)))) := by
      rw [← F.comp_assoc, ← F.comp_assoc, prodMap_comp, ← F.comp_assoc, prodMap_comp, F.id_comp, F.id_comp, F.comp_assoc]
    rw [hstep1, ← hevRel, ← F.comp_assoc (prodMap F (Φ.mapHom (expIncl E A B)) _), hnat3,
      ← expEv_sing E A B, Φ.map_comp, F.comp_assoc (logicalProdIso Φ (expObj E A B) A).inv,
      F.comp_assoc (Φ.mapHom (expEv E A B)), hsing, ← F.comp_assoc (logicalProdIso Φ (expObj E A B) A).inv,
      ← F.comp_assoc (prodMap F (Φ.mapHom eE.hom) _), hnat2]
  rw [← hev_eq]
  exact isExp_of_iso F (exp_isExponential F (Φ.mapObj A) (Φ.mapObj B)) isoExp

/-! ## Section 3: Morita Equivalence of τ-Models and τ^λ-Models -/

private noncomputable def extendInterp {Sig : TauSignature} {F : TauTopos}
    (M : TauModel Sig F) : TauLamType Sig.Sorts → F.Obj
  | .base s => M.interpSort s
  | .unit => F.term
  | .prod A B => F.prod (extendInterp M A) (extendInterp M B)
  | .power A => F.pow (extendInterp M A)
  | .func A B => expObj F (extendInterp M A) (extendInterp M B)

private noncomputable def extendTauModel {Sig : TauSignature} {F : TauTopos}
    (M : TauModel Sig F) : TauLamModel Sig F where
  toTauModel := M
  interpLam := extendInterp M
  lam_base := fun _ => rfl
  lam_unit := rfl
  lam_prod := fun _ _ => rfl
  lam_power := fun _ => rfl
  lam_eval := fun A B => expEv F (extendInterp M A) (extendInterp M B)
  lam_isExp := fun A B => exp_isExponential F (extendInterp M A) (extendInterp M B)

private noncomputable def liftIsoLam {Sig : TauSignature} {F : TauTopos}
    (N1 N2 : TauLamModel Sig F) (α : TauModelIso N1.toTauModel N2.toTauModel) :
    ∀ T : TauLamType Sig.Sorts, Iso F.toCat (N1.interpLam T) (N2.interpLam T)
  | .base s => iso_trans (eqToIso F.toCat (N1.lam_base s))
      (iso_trans (α.isoSort s) (eqToIso F.toCat (N2.lam_base s).symm))
  | .unit => iso_trans (eqToIso F.toCat N1.lam_unit) (eqToIso F.toCat N2.lam_unit.symm)
  | .prod A B => iso_trans (eqToIso F.toCat (N1.lam_prod A B))
      (iso_trans (prodIso F (liftIsoLam N1 N2 α A) (liftIsoLam N1 N2 α B)) (eqToIso F.toCat (N2.lam_prod A B).symm))
  | .power A => iso_trans (eqToIso F.toCat (N1.lam_power A))
      (iso_trans (powIsoOfIso F (liftIsoLam N1 N2 α A)).1 (eqToIso F.toCat (N2.lam_power A).symm))
  | .func A B =>
      let eA := liftIsoLam N1 N2 α A
      let eB := liftIsoLam N1 N2 α B
      let h1 := N1.lam_isExp A B
      let h2 := N2.lam_isExp A B
      let ev1' := F.comp (prodMap F (F.id (N1.interpLam (.func A B))) eA.inv)
        (F.comp (N1.lam_eval A B) eB.hom)
      let ev2' := F.comp (prodMap F (F.id (N2.interpLam (.func A B))) eA.hom)
        (F.comp (N2.lam_eval A B) eB.inv)
      let φ := Classical.choose (h2 (N1.interpLam (.func A B)) ev1')
      let ψ := Classical.choose (h1 (N2.interpLam (.func A B)) ev2')
      have hφ : F.comp (prodMap F φ (F.id (N2.interpLam A))) (N2.lam_eval A B) = ev1' :=
        (Classical.choose_spec (h2 (N1.interpLam (.func A B)) ev1')).1
      have hψ : F.comp (prodMap F ψ (F.id (N1.interpLam A))) (N1.lam_eval A B) = ev2' :=
        (Classical.choose_spec (h1 (N2.interpLam (.func A B)) ev2')).1
      have hφψ : F.comp φ ψ = F.id (N1.interpLam (.func A B)) := by
        have hc : F.comp (prodMap F (F.comp φ ψ) (F.id (N1.interpLam A))) (N1.lam_eval A B) = N1.lam_eval A B := by
          rw [← F.id_comp (F.id (N1.interpLam A)), ← prodMap_comp, F.comp_assoc, hψ]
          dsimp only [ev2']
          rw [← F.comp_assoc, prodMap_comp, F.comp_id, F.id_comp,
            ← F.id_comp φ, ← F.comp_id eA.hom, ← prodMap_comp,
            F.comp_assoc, ← F.comp_assoc (prodMap F φ _), hφ]
          dsimp only [ev1']
          rw [← F.comp_assoc, ← F.comp_assoc, prodMap_comp, F.comp_id, eA.hom_inv, prodMap_id, F.id_comp,
            F.comp_assoc, eB.hom_inv, F.comp_id]
        have hi : F.comp (prodMap F (F.id _) (F.id (N1.interpLam A))) (N1.lam_eval A B) = N1.lam_eval A B := by
          rw [prodMap_id, F.id_comp]
        exact ((Classical.choose_spec (h1 _ (N1.lam_eval A B))).2 _ hc).trans
          ((Classical.choose_spec (h1 _ (N1.lam_eval A B))).2 _ hi).symm
      have hψφ : F.comp ψ φ = F.id (N2.interpLam (.func A B)) := by
        have hc : F.comp (prodMap F (F.comp ψ φ) (F.id (N2.interpLam A))) (N2.lam_eval A B) = N2.lam_eval A B := by
          rw [← F.id_comp (F.id (N2.interpLam A)), ← prodMap_comp, F.comp_assoc, hφ]
          dsimp only [ev1']
          rw [← F.comp_assoc, prodMap_comp, F.comp_id, F.id_comp,
            ← F.id_comp ψ, ← F.comp_id eA.inv, ← prodMap_comp,
            F.comp_assoc, ← F.comp_assoc (prodMap F ψ _), hψ]
          dsimp only [ev2']
          rw [← F.comp_assoc, ← F.comp_assoc, prodMap_comp, F.comp_id, eA.inv_hom, prodMap_id, F.id_comp,
            F.comp_assoc, eB.inv_hom, F.comp_id]
        have hi : F.comp (prodMap F (F.id _) (F.id (N2.interpLam A))) (N2.lam_eval A B) = N2.lam_eval A B := by
          rw [prodMap_id, F.id_comp]
        exact ((Classical.choose_spec (h2 _ (N2.lam_eval A B))).2 _ hc).trans
          ((Classical.choose_spec (h2 _ (N2.lam_eval A B))).2 _ hi).symm
      ⟨φ, ψ, hφψ, hψφ⟩

private noncomputable def liftTauModelIso {Sig : TauSignature} {F : TauTopos}
    (N1 N2 : TauLamModel Sig F) (α : TauModelIso N1.toTauModel N2.toTauModel) :
    TauLamModelIso N1 N2 where
  toTauModelIso := α
  isoLam := liftIsoLam N1 N2 α
  isoLam_base := fun s => by
    dsimp only [liftIsoLam, iso_trans, eqToIso]
    rw [F.comp_assoc, F.comp_assoc, eqToHom_trans, eqToHom_rfl, F.comp_id]
  isoLam_unit := by
    dsimp only [liftIsoLam, iso_trans, eqToIso]
    rw [F.comp_assoc, eqToHom_trans, eqToHom_rfl, F.comp_id]
  isoLam_prod := fun A B => by
    dsimp only [liftIsoLam, iso_trans, eqToIso, prodIso]
    rw [F.comp_assoc, F.comp_assoc, eqToHom_trans, eqToHom_rfl, F.comp_id]
  isoLam_power := fun A => by
    rcases (powIsoOfIso F (liftIsoLam N1 N2 α A)).2 with ⟨mIso, hmIso⟩
    refine ⟨mIso, ?_⟩
    rw [hmIso]
    congr 1
    dsimp only [liftIsoLam, iso_trans, eqToIso]
    rw [F.comp_assoc, F.comp_assoc, eqToHom_trans, eqToHom_rfl, F.comp_id,
      ← F.comp_assoc, eqToHom_trans, eqToHom_rfl, F.id_comp]
  isoLam_eval := fun A B => by
    dsimp only [liftIsoLam]
    have hφ := (Classical.choose_spec (N2.lam_isExp A B (N1.interpLam (.func A B))
      (F.comp (prodMap F (F.id (N1.interpLam (.func A B))) (liftIsoLam N1 N2 α A).inv)
        (F.comp (N1.lam_eval A B) (liftIsoLam N1 N2 α B).hom)))).1
    rw [← F.comp_id (liftIsoLam N1 N2 α A).hom, ← F.id_comp (Classical.choose _), ← prodMap_comp,
      F.comp_assoc, hφ, ← F.comp_assoc, prodMap_comp, F.comp_id, (liftIsoLam N1 N2 α A).hom_inv,
      prodMap_id, F.id_comp]

private lemma liftTauModelIso_uniq {Sig : TauSignature} {F : TauTopos}
    (N1 N2 : TauLamModel Sig F) (α : TauModelIso N1.toTauModel N2.toTauModel)
    (β1 β2 : TauLamModelIso N1 N2)
    (h1 : β1.toTauModelIso = α) (h2 : β2.toTauModelIso = α) :
    ∀ T : TauLamType Sig.Sorts, (β1.isoLam T).hom = (β2.isoLam T).hom := by
  intro T
  induction T with
  | base s =>
      apply iso_hom_mono (eqToIso F.toCat (N2.lam_base s))
      dsimp only [eqToIso]
      rw [β1.isoLam_base s, β2.isoLam_base s, h1, h2]
  | unit =>
      apply iso_hom_mono (eqToIso F.toCat N2.lam_unit)
      dsimp only [eqToIso]
      rw [β1.isoLam_unit, β2.isoLam_unit]
  | prod A B ihA ihB =>
      apply iso_hom_mono (eqToIso F.toCat (N2.lam_prod A B))
      dsimp only [eqToIso]
      rw [β1.isoLam_prod A B, β2.isoLam_prod A B, ihA, ihB]
  | power A ihA =>
      let p1 : Iso F.toCat (F.pow (N1.interpLam A)) (F.pow (N2.interpLam A)) :=
        iso_trans (eqToIso F.toCat (N1.lam_power A).symm)
          (iso_trans (β1.isoLam (.power A)) (eqToIso F.toCat (N2.lam_power A)))
      let p2 : Iso F.toCat (F.pow (N1.interpLam A)) (F.pow (N2.interpLam A)) :=
        iso_trans (eqToIso F.toCat (N1.lam_power A).symm)
          (iso_trans (β2.isoLam (.power A)) (eqToIso F.toCat (N2.lam_power A)))
      have hp12 : p1.hom = p2.hom := by
        apply powIso_uniq F (β1.isoLam A) p1 p2 (β1.isoLam_power A)
        rcases β2.isoLam_power A with ⟨u, hu⟩
        refine ⟨u, ?_⟩
        rw [hu, ihA]; rfl
      dsimp only [p1, p2, iso_trans, eqToIso] at hp12
      have h'' := congrArg (fun w => F.comp (eqToHom F.toCat (N1.lam_power A)) w) hp12
      rw [← F.comp_assoc, eqToHom_trans, eqToHom_rfl, F.id_comp,
        ← F.comp_assoc, eqToHom_trans, eqToHom_rfl, F.id_comp] at h''
      apply iso_hom_mono (eqToIso F.toCat (N2.lam_power A))
      exact h''
  | func A B ihA ihB =>
      have hEq1 : F.comp (prodMap F (β1.isoLam (.func A B)).hom (F.id (N2.interpLam A))) (N2.lam_eval A B) =
          F.comp (prodMap F (F.id (N1.interpLam (.func A B))) (β1.isoLam A).inv)
            (F.comp (N1.lam_eval A B) (β1.isoLam B).hom) := by
        rw [← (β1.isoLam A).inv_hom, ← F.id_comp (β1.isoLam (.func A B)).hom, ← prodMap_comp,
          F.comp_assoc, β1.isoLam_eval A B]
      have hEq2 : F.comp (prodMap F (β2.isoLam (.func A B)).hom (F.id (N2.interpLam A))) (N2.lam_eval A B) =
          F.comp (prodMap F (F.id (N1.interpLam (.func A B))) (β1.isoLam A).inv)
            (F.comp (N1.lam_eval A B) (β1.isoLam B).hom) := by
        have hinvA : (β2.isoLam A).inv = (β1.isoLam A).inv := by
          apply iso_hom_mono (β1.isoLam A)
          rw [(β1.isoLam A).inv_hom, ihA, (β2.isoLam A).inv_hom]
        rw [← (β2.isoLam A).inv_hom, ← F.id_comp (β2.isoLam (.func A B)).hom, ← prodMap_comp,
          F.comp_assoc, β2.isoLam_eval A B, hinvA, ihB]
      have hU := Classical.choose_spec (N2.lam_isExp A B (N1.interpLam (.func A B))
        (F.comp (prodMap F (F.id (N1.interpLam (.func A B))) (β1.isoLam A).inv)
          (F.comp (N1.lam_eval A B) (β1.isoLam B).hom)))
      exact (hU.2 _ hEq1).trans (hU.2 _ hEq2).symm

private lemma translate_mono {Sig : TauSignature} {F : TauTopos}
    (N : TauLamModel Sig F) (T : TauLamType Sig.Sorts) :
    ∃ ι : F.Hom (N.interpLam T) (interpTauType F N.interpSort (translateType T)),
      IsMono F.toCat ι := by
  induction T with
  | base s => exact ⟨eqToHom F.toCat (N.lam_base s), iso_hom_mono (eqToIso F.toCat (N.lam_base s))⟩
  | unit => exact ⟨eqToHom F.toCat N.lam_unit, iso_hom_mono (eqToIso F.toCat N.lam_unit)⟩
  | prod A B ihA ihB =>
      rcases ihA with ⟨ιA, hιA⟩
      rcases ihB with ⟨ιB, hιB⟩
      exact ⟨F.comp (eqToHom F.toCat (N.lam_prod A B)) (prodMap F ιA ιB),
        mono_comp (iso_hom_mono (eqToIso F.toCat (N.lam_prod A B))) (prodMap_mono F hιA hιB)⟩
  | power A ihA =>
      rcases ihA with ⟨ιA, hιA⟩
      exact ⟨F.comp (eqToHom F.toCat (N.lam_power A)) (directImage F ιA hιA),
        mono_comp (iso_hom_mono (eqToIso F.toCat (N.lam_power A))) (directImage_mono F ιA hιA)⟩
  | func A B ihA ihB =>
      rcases ihA with ⟨ιA, hιA⟩
      rcases ihB with ⟨ιB, hιB⟩
      let e := expIsoOfIsExp (prodMap_id F) (prodMap_comp F) (N.lam_isExp A B)
        (exp_isExponential F (N.interpLam A) (N.interpLam B))
      let m1 : F.Hom (N.interpLam (.func A B)) (F.pow (F.prod (N.interpLam A) (N.interpLam B))) :=
        F.comp e.hom (expIncl F (N.interpLam A) (N.interpLam B))
      have hm1 : IsMono F.toCat m1 := mono_comp (iso_hom_mono e) (expIncl_mono F _ _)
      let m2 : F.Hom (F.prod (N.interpLam A) (N.interpLam B))
          (F.prod (interpTauType F N.interpSort (translateType A))
                  (interpTauType F N.interpSort (translateType B))) := prodMap F ιA ιB
      have hm2 : IsMono F.toCat m2 := prodMap_mono F hιA hιB
      exact ⟨F.comp m1 (directImage F m2 hm2), mono_comp hm1 (directImage_mono F m2 hm2)⟩

/-! ## Section 4: Mitchell-Bénabou Equivalence (`LogicalFunctor T F ≃ MBModel T F`) -/

private def idLogicalFunctor (T : TauTopos) : LogicalFunctor T T where
  mapObj A := A
  mapHom f := f
  map_id _ := rfl
  map_comp _ _ := rfl
  pres_term X := ⟨T.termHom X, fun u => T.termHom_uniq u⟩
  pres_prod A B := fun f g =>
    ⟨T.pair f g, ⟨T.pair_fst f g, T.pair_snd f g⟩,
      fun v hv => by rw [T.pair_uniq v, hv.1, hv.2]⟩
  pres_pb f g :=
    ⟨T.pbComm f g, fun q1 q2 hq =>
      ⟨T.pbLift q1 q2 hq, ⟨T.pbLift_fst q1 q2 hq, T.pbLift_snd q1 q2 hq⟩,
        fun v hv => T.pbLift_uniq v _ (hv.1.trans (T.pbLift_fst q1 q2 hq).symm)
          (hv.2.trans (T.pbLift_snd q1 q2 hq).symm)⟩⟩
  pres_pow A := by
    have hpair : T.pair (@T.fst (T.pow A) A) (@T.snd (T.pow A) A) = T.id (T.prod (T.pow A) A) := by
      rw [T.pair_uniq (T.id _), T.id_comp, T.id_comp]
    rw [hpair, T.comp_id]
    refine ⟨T.mem_mono A, fun X R r hr => ?_⟩
    refine ⟨T.classify r hr, ⟨T.classifyMap r hr, ⟨(classify_comm' T r hr).symm, fun q1 q2 hq => ?_⟩⟩, ?_⟩
    · have hq' : T.comp q1 (T.pair (T.comp T.fst (T.classify r hr)) T.snd) = T.comp q2 (T.mem A) := by
        dsimp only [prodMap] at hq; rw [T.comp_id] at hq; exact hq
      let v := T.classify_pbLift r hr q1 q2 hq'
      have hv1 : T.comp v r = q1 := T.classify_pbLift_fst r hr q1 q2 hq'
      have hv2 : T.comp v (T.classifyMap r hr) = q2 := by
        apply T.mem_mono A
        rw [T.comp_assoc, classify_comm' T r hr, ← T.comp_assoc, hv1, hq]
      exact ⟨v, ⟨hv1, hv2⟩, fun w hw => hr _ _ (hw.1.trans hv1.symm)⟩
    · rintro χ' ⟨u, hu⟩
      apply T.classify_uniq r hr χ' u
      · have h := hu.1.symm; dsimp only [prodMap] at h; rw [T.comp_id] at h; exact h
      · intro Z q1 q2 hq
        have hq' : T.comp q1 (prodMap T χ' (T.id A)) = T.comp q2 (T.mem A) := by
          dsimp only [prodMap]; rw [T.comp_id]; exact hq
        rcases hu.2 q1 q2 hq' with ⟨v, ⟨hv1, _⟩, _⟩
        exact ⟨v, hv1⟩

private def toMB {T F : TauTopos} (Φ : LogicalFunctor T F) : MBModel T F where
  interpSort A := Φ.mapObj A
  interpRelObj r := Φ.mapObj r.1
  interpRel := fun ⟨A, B, f⟩ => F.pair (F.id (Φ.mapObj A)) (Φ.mapHom f)
  interpRel_mono := fun ⟨A, B, f⟩ => mono_of_left_inv F.fst (F.pair_fst _ _)
  domIso := fun {A _} _ => iso_refl F.toCat (Φ.mapObj A)
  domIso_hom := fun {A _} _ => (F.pair_fst (F.id (Φ.mapObj A)) _).symm
  mb_id A := by
    change F.comp (F.id (Φ.mapObj A)) (F.comp (F.pair (F.id (Φ.mapObj A)) (Φ.mapHom (T.id A))) F.snd) =
      F.id (Φ.mapObj A)
    rw [F.id_comp, F.pair_snd, Φ.map_id]
  mb_comp f g := by
    change F.comp (F.id _) (F.comp (F.pair (F.id _) (Φ.mapHom (T.comp f g))) F.snd) =
      F.comp (F.comp (F.id _) (F.comp (F.pair (F.id _) (Φ.mapHom f)) F.snd))
             (F.comp (F.id _) (F.comp (F.pair (F.id _) (Φ.mapHom g)) F.snd))
    rw [F.id_comp, F.pair_snd, F.id_comp, F.pair_snd, F.id_comp, F.pair_snd, Φ.map_comp]
  mb_term := Φ.pres_term
  mb_prod A B := by
    have hmap : ∀ {X Y : T.Obj} (f : T.Hom X Y),
        F.comp (iso_refl F.toCat (Φ.mapObj X)).inv (F.comp (F.pair (F.id (Φ.mapObj X)) (Φ.mapHom f)) F.snd) =
        Φ.mapHom f := fun f => by dsimp only [iso_refl]; rw [F.id_comp, F.pair_snd]
    show IsBinaryProduct F.toCat
      (F.comp (iso_refl F.toCat (Φ.mapObj (T.prod A B))).inv
        (F.comp (F.pair (F.id (Φ.mapObj (T.prod A B))) (Φ.mapHom (@T.fst A B))) F.snd))
      (F.comp (iso_refl F.toCat (Φ.mapObj (T.prod A B))).inv
        (F.comp (F.pair (F.id (Φ.mapObj (T.prod A B))) (Φ.mapHom (@T.snd A B))) F.snd))
    rw [hmap, hmap]
    exact Φ.pres_prod A B
  mb_pb f g := by
    have hmap : ∀ {X Y : T.Obj} (h : T.Hom X Y),
        F.comp (iso_refl F.toCat (Φ.mapObj X)).inv (F.comp (F.pair (F.id (Φ.mapObj X)) (Φ.mapHom h)) F.snd) =
        Φ.mapHom h := fun h => by dsimp only [iso_refl]; rw [F.id_comp, F.pair_snd]
    show IsPullback F.toCat
      (F.comp (iso_refl F.toCat (Φ.mapObj (T.pb f g))).inv
        (F.comp (F.pair (F.id (Φ.mapObj (T.pb f g))) (Φ.mapHom (T.pbFst f g))) F.snd))
      (F.comp (iso_refl F.toCat (Φ.mapObj (T.pb f g))).inv
        (F.comp (F.pair (F.id (Φ.mapObj (T.pb f g))) (Φ.mapHom (T.pbSnd f g))) F.snd))
      (F.comp (iso_refl F.toCat (Φ.mapObj _)).inv
        (F.comp (F.pair (F.id (Φ.mapObj _)) (Φ.mapHom f)) F.snd))
      (F.comp (iso_refl F.toCat (Φ.mapObj _)).inv
        (F.comp (F.pair (F.id (Φ.mapObj _)) (Φ.mapHom g)) F.snd))
    rw [hmap, hmap, hmap, hmap]
    exact Φ.pres_pb f g
  mb_pow A := by
    have hmap : ∀ {X Y : T.Obj} (h : T.Hom X Y),
        F.comp (iso_refl F.toCat (Φ.mapObj X)).inv (F.comp (F.pair (F.id (Φ.mapObj X)) (Φ.mapHom h)) F.snd) =
        Φ.mapHom h := fun h => by dsimp only [iso_refl]; rw [F.id_comp, F.pair_snd]
    show IsPowerObject F.toCat F.prod (prodMap F) (Φ.mapObj A) (Φ.mapObj (T.pow A)) (Φ.mapObj (T.memObj A))
      (F.comp
        (F.comp (iso_refl F.toCat (Φ.mapObj (T.memObj A))).inv
          (F.comp (F.pair (F.id (Φ.mapObj (T.memObj A))) (Φ.mapHom (T.mem A))) F.snd))
        (F.pair
          (F.comp (iso_refl F.toCat (Φ.mapObj (T.prod (T.pow A) A))).inv
            (F.comp (F.pair (F.id (Φ.mapObj (T.prod (T.pow A) A))) (Φ.mapHom (@T.fst (T.pow A) A))) F.snd))
          (F.comp (iso_refl F.toCat (Φ.mapObj (T.prod (T.pow A) A))).inv
            (F.comp (F.pair (F.id (Φ.mapObj (T.prod (T.pow A) A))) (Φ.mapHom (@T.snd (T.pow A) A))) F.snd))))
    rw [hmap, hmap, hmap]
    exact Φ.pres_pow A

private def toLog {T F : TauTopos} (M : MBModel T F) : LogicalFunctor T F where
  mapObj A := M.interpSort A
  mapHom := fun {A B} f => F.comp (M.domIso f).inv (F.comp (M.interpRel ⟨A, B, f⟩) F.snd)
  map_id := M.mb_id
  map_comp := M.mb_comp
  pres_term := M.mb_term
  pres_prod := M.mb_prod
  pres_pb := M.mb_pb
  pres_pow := M.mb_pow

private noncomputable def tauTypeIsoOfSortIso (F : TauTopos) {S : Type} {I1 I2 : S → F.Obj}
    (eSort : ∀ s : S, Iso F.toCat (I1 s) (I2 s)) :
    ∀ T : TauType S, Iso F.toCat (interpTauType F I1 T) (interpTauType F I2 T)
  | .base s => eSort s
  | .unit => iso_refl F.toCat F.term
  | .prod A B => prodIso F (tauTypeIsoOfSortIso F eSort A) (tauTypeIsoOfSortIso F eSort B)
  | .power A => (powIsoOfIso F (tauTypeIsoOfSortIso F eSort A)).1

private lemma mb_equiv (T F : TauTopos) :
    ∃ (toMB' : LogicalFunctor T F → MBModel T F)
      (toLog' : MBModel T F → LogicalFunctor T F),
      (∀ Φ : LogicalFunctor T F, Nonempty (LogicalFunctorIso (toLog' (toMB' Φ)) Φ)) ∧
      (∀ M : MBModel T F, Nonempty (TauModelIso (toMB' (toLog' M)).toTauModel M.toTauModel)) ∧
      (∀ Φ Ψ : LogicalFunctor T F,
        (Nonempty (LogicalFunctorIso Φ Ψ) ↔
         Nonempty (TauModelIso (toMB' Φ).toTauModel (toMB' Ψ).toTauModel))) ∧
      Nonempty (MBModel T T) := by
  refine ⟨toMB, toLog, ?_, ?_, ?_, ⟨toMB (idLogicalFunctor T)⟩⟩
  · intro Φ
    refine ⟨⟨fun A => iso_refl F.toCat (Φ.mapObj A), fun {A B} f => ?_⟩⟩
    change F.comp (F.comp (F.id (Φ.mapObj A)) (F.comp (F.pair (F.id (Φ.mapObj A)) (Φ.mapHom f)) F.snd))
        (F.id (Φ.mapObj B)) = F.comp (F.id (Φ.mapObj A)) (Φ.mapHom f)
    rw [F.id_comp, F.pair_snd, F.comp_id, F.id_comp]
  · intro M
    refine ⟨⟨fun A => iso_refl F.toCat (M.interpSort A),
      tauTypeIsoOfSortIso F (fun A => iso_refl F.toCat (M.interpSort A)),
      fun _ => rfl, rfl, fun _ _ => rfl, fun A => (powIsoOfIso F _).2,
      fun ⟨A, B, f⟩ => iso_symm (M.domIso f), fun ⟨A, B, f⟩ => ?_⟩⟩
    let aObj : F.Obj := M.interpSort A
    let bObj : F.Obj := M.interpSort B
    let relF : F.Hom (M.interpRelObj ⟨A, B, f⟩) (F.prod aObj bObj) := M.interpRel ⟨A, B, f⟩
    let dInv : F.Hom aObj (M.interpRelObj ⟨A, B, f⟩) := (M.domIso f).inv
    have h1 : F.comp (F.pair (F.id aObj) (F.comp dInv (F.comp relF F.snd)))
        (prodMap F (F.id aObj) (F.id bObj)) =
        F.pair (F.id aObj) (F.comp dInv (F.comp relF F.snd)) := by
      rw [prodMap_id, F.comp_id]
    have h2 : F.comp dInv relF =
        F.pair (F.id aObj) (F.comp dInv (F.comp relF F.snd)) := by
      rw [pair_eq_iff, F.comp_assoc, F.pair_fst, F.pair_snd, F.comp_assoc]
      refine ⟨?_, rfl⟩
      have hdom : F.comp relF F.fst = (M.domIso f).hom := (M.domIso_hom f).symm
      rw [hdom]
      exact (M.domIso f).inv_hom
    exact h2.trans h1.symm
  · intro Φ Ψ
    constructor
    · rintro ⟨α⟩
      refine ⟨⟨α.compIso, tauTypeIsoOfSortIso F α.compIso,
        fun _ => rfl, rfl, fun _ _ => rfl, fun A => (powIsoOfIso F _).2,
        fun ⟨A, _, _⟩ => α.compIso A, fun ⟨A, B, f⟩ => ?_⟩⟩
      change F.comp (α.compIso A).hom (F.pair (F.id (Ψ.mapObj A)) (Ψ.mapHom f)) =
        F.comp (F.pair (F.id (Φ.mapObj A)) (Φ.mapHom f)) (prodMap F (α.compIso A).hom (α.compIso B).hom)
      rw [pair_comp, F.comp_id, pair_prodMap, F.id_comp, α.naturality f]
    · rintro ⟨β⟩
      refine ⟨⟨β.isoSort, fun {A B} f => ?_⟩⟩
      let r : (mbSignature T).Rel := ⟨A, B, f⟩
      let bRel : F.Hom (Φ.mapObj A) (Ψ.mapObj A) := (β.isoRel r).hom
      let iA : F.Hom (Φ.mapObj A) (Ψ.mapObj A) := (β.isoSort A).hom
      let iB : F.Hom (Φ.mapObj B) (Ψ.mapObj B) := (β.isoSort B).hom
      have h : F.comp bRel (F.pair (F.id (Ψ.mapObj A)) (Ψ.mapHom f)) =
          F.comp (F.pair (F.id (Φ.mapObj A)) (Φ.mapHom f)) (prodMap F iA iB) := by
        have h0 : F.comp bRel (F.pair (F.id (Ψ.mapObj A)) (Ψ.mapHom f)) =
            F.comp (F.pair (F.id (Φ.mapObj A)) (Φ.mapHom f))
              (β.isoType (.prod (.base A) (.base B))).hom := β.rel_comm r
        have hprod : (β.isoType (.prod (.base A) (.base B))).hom = prodMap F iA iB := by
          rw [β.isoType_prod (.base A) (.base B), β.isoType_base A, β.isoType_base B]; rfl
        exact h0.trans (congrArg (F.comp _) hprod)
      have h1 := congrArg (fun u => F.comp u F.fst) h
      have h2 := congrArg (fun u => F.comp u F.snd) h
      rw [F.comp_assoc, F.pair_fst, F.comp_id, pair_prodMap, F.pair_fst, F.id_comp] at h1
      rw [F.comp_assoc, F.pair_snd, pair_prodMap, F.pair_snd] at h2
      rw [h1] at h2
      exact h2.symm

/-! ## Section 5: Concrete Non-Vacuity Witness (`FinSet`) -/

private def finFst {m n : Nat} (k : Fin (m * n)) : Fin m :=
  ⟨k.1 / n, Nat.div_lt_of_lt_mul (Nat.mul_comm m n ▸ k.2)⟩

private def finSnd {m n : Nat} (k : Fin (m * n)) : Fin n :=
  ⟨k.1 % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (fun h => by
    subst h; exact Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq k.2 (Nat.mul_zero m))))⟩

private def finPair {m n : Nat} (i : Fin m) (j : Fin n) : Fin (m * n) :=
  ⟨i.1 * n + j.1, by
    have h1 : (i.1 + 1) * n ≤ m * n := Nat.mul_le_mul_right n i.2
    have h2 : i.1 * n + j.1 < i.1 * n + n := Nat.add_lt_add_left j.2 _
    have h3 : i.1 * n + n = (i.1 + 1) * n := by rw [Nat.add_mul, Nat.one_mul]
    exact Nat.lt_of_lt_of_le (h3 ▸ h2) h1⟩

private lemma finFst_finPair {m n : Nat} (i : Fin m) (j : Fin n) : finFst (finPair i j) = i := by
  apply Fin.ext
  dsimp only [finFst, finPair]
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h => by subst h; exact Nat.not_lt_zero _ j.2)
  rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt j.2, Nat.add_zero]

private lemma finSnd_finPair {m n : Nat} (i : Fin m) (j : Fin n) : finSnd (finPair i j) = j := by
  apply Fin.ext
  dsimp only [finSnd, finPair]
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]

private lemma finPair_eta {m n : Nat} (k : Fin (m * n)) : finPair (finFst k) (finSnd k) = k := by
  apply Fin.ext
  dsimp only [finPair, finFst, finSnd]
  rw [Nat.mul_comm, Nat.div_add_mod]

private def listIdxOf {α : Type} [DecidableEq α] (a : α) : (l : List α) → a ∈ l → Fin l.length
  | [], h => absurd h (List.not_mem_nil)
  | x :: xs, h =>
      if hax : a = x then ⟨0, Nat.zero_lt_succ _⟩
      else
        let r := listIdxOf a xs (by cases h with | head => exact absurd rfl hax | tail _ hm => exact hm)
        ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩

private lemma listIdxOf_get {α : Type} [DecidableEq α] (a : α) :
    ∀ (l : List α) (h : a ∈ l), l[listIdxOf a l h] = a
  | [], h => absurd h List.not_mem_nil
  | x :: xs, h => by
      dsimp only [listIdxOf]
      split
      · next hax => exact hax.symm
      · next hax => exact listIdxOf_get a xs _

private lemma list_get_inj {α : Type} :
    ∀ (l : List α) (_ : l.Nodup) (i j : Fin l.length), l[i] = l[j] → i = j
  | [], _, i, _, _ => absurd i.2 (Nat.not_lt_zero _)
  | x :: xs, hnd, ⟨0, _⟩, ⟨0, _⟩, _ => rfl
  | x :: xs, hnd, ⟨0, _⟩, ⟨j + 1, hj⟩, heq => by
      have hmem : xs[j]'(Nat.lt_of_succ_lt_succ hj) ∈ xs := List.getElem_mem _
      have heq' : x = xs[j]'(Nat.lt_of_succ_lt_succ hj) := heq
      rw [← heq'] at hmem
      exact absurd hmem (List.nodup_cons.mp hnd).1
  | x :: xs, hnd, ⟨i + 1, hi⟩, ⟨0, _⟩, heq => by
      have hmem : xs[i]'(Nat.lt_of_succ_lt_succ hi) ∈ xs := List.getElem_mem _
      have heq' : xs[i]'(Nat.lt_of_succ_lt_succ hi) = x := heq
      rw [heq'] at hmem
      exact absurd hmem (List.nodup_cons.mp hnd).1
  | x :: xs, hnd, ⟨i + 1, hi⟩, ⟨j + 1, hj⟩, heq => by
      have h := list_get_inj xs (List.nodup_cons.mp hnd).2 ⟨i, Nat.lt_of_succ_lt_succ hi⟩
        ⟨j, Nat.lt_of_succ_lt_succ hj⟩ heq
      exact Fin.ext (congrArg Nat.succ (congrArg Fin.val h))

private def finPbList {m n d : Nat} (f : Fin m → Fin d) (g : Fin n → Fin d) : List (Fin (m * n)) :=
  (List.finRange (m * n)).filter (fun k => f (finFst k) == g (finSnd k))

private def finMemList (n : Nat) : List (Fin (2 ^ n * n)) :=
  (List.finRange (2 ^ n * n)).filter (fun k => (finFst k).1.testBit (finSnd k).1)

private def finClassifyBits {x n r : Nat} (f : Fin r → Fin (x * n)) (i : Fin x) :
    (k : Nat) → k ≤ n → Nat
  | 0, _ => 0
  | k + 1, hk =>
      let rest := finClassifyBits f i k (Nat.le_of_lt hk)
      if ∃ y : Fin r, f y = finPair i ⟨k, hk⟩ then rest + 2 ^ k else rest

private lemma finClassifyBits_lt {x n r : Nat} (f : Fin r → Fin (x * n)) (i : Fin x) :
    ∀ (k : Nat) (hk : k ≤ n), finClassifyBits f i k hk < 2 ^ k
  | 0, _ => Nat.zero_lt_one
  | k + 1, hk => by
      dsimp only [finClassifyBits]
      have ih := finClassifyBits_lt f i k (Nat.le_of_lt hk)
      have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
      split
      · rw [h2]; exact Nat.add_lt_add_right ih _
      · rw [h2]; exact Nat.lt_of_lt_of_le ih (Nat.le_add_right _ _)

private lemma finClassifyBits_testBit {x n r : Nat} (f : Fin r → Fin (x * n)) (i : Fin x) :
    ∀ (k : Nat) (hk : k ≤ n) (a : Nat) (ha : a < k),
      (finClassifyBits f i k hk).testBit a = decide (∃ y : Fin r, f y = finPair i ⟨a, Nat.lt_of_lt_of_le ha hk⟩)
  | 0, _, _, ha => absurd ha (Nat.not_lt_zero _)
  | k + 1, hk, a, ha => by
      dsimp only [finClassifyBits]
      have ih_lt := finClassifyBits_lt f i k (Nat.le_of_lt hk)
      by_cases hak : a = k
      · subst hak
        split
        · next hex =>
            rw [Nat.testBit_eq_decide_div_mod_eq, Nat.add_div_right _ (Nat.two_pow_pos a),
              Nat.div_eq_of_lt ih_lt]
            simp [hex]
        · next hnex =>
            rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt ih_lt]
            simp [hnex]
      · have halt : a < k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ ha) hak
        split
        · have hbit : ∀ m : Nat, (m + 2 ^ k).testBit a = m.testBit a := fun m => by
            rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
            have hpow : 2 ^ k = 2 ^ a * (2 * 2 ^ (k - a - 1)) := by
              rw [← Nat.pow_succ', ← Nat.pow_add]
              congr 1; omega
            rw [hpow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos a), Nat.add_mul_mod_self_left]
          rw [hbit, finClassifyBits_testBit f i k _ a halt]
        · exact finClassifyBits_testBit f i k _ a halt

private noncomputable def finSetTopos : TauTopos where
  Obj := Nat
  Hom m n := Fin m → Fin n
  id _ := fun x => x
  comp f g := fun x => g (f x)
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl
  term := 1
  termHom _ _ := ⟨0, Nat.zero_lt_one⟩
  termHom_uniq f := by funext x; apply Fin.ext; exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (f x).2)
  prod m n := m * n
  fst := finFst
  snd := finSnd
  pair f g x := finPair (f x) (g x)
  pair_fst f g := by funext x; exact finFst_finPair (f x) (g x)
  pair_snd f g := by funext x; exact finSnd_finPair (f x) (g x)
  pair_uniq u := by funext x; exact (finPair_eta (u x)).symm
  pb f g := (finPbList f g).length
  pbFst f g i := finFst ((finPbList f g)[i])
  pbSnd f g i := finSnd ((finPbList f g)[i])
  pbComm f g := by
    funext i
    have hmem := List.getElem_mem i.2
    have hf := (List.mem_filter.mp hmem).2
    exact beq_iff_eq.mp hf
  pbLift q1 q2 h z :=
    listIdxOf (finPair (q1 z) (q2 z)) (finPbList _ _) (by
      rw [finPbList, List.mem_filter]
      refine ⟨List.mem_finRange _, beq_iff_eq.mpr ?_⟩
      rw [finFst_finPair, finSnd_finPair]
      exact congrFun h z)
  pbLift_fst q1 q2 h := by
    funext z
    dsimp only
    rw [listIdxOf_get, finFst_finPair]
  pbLift_snd q1 q2 h := by
    funext z
    dsimp only
    rw [listIdxOf_get, finSnd_finPair]
  pbLift_uniq u v h1 h2 := by
    funext z
    apply list_get_inj (finPbList _ _) ((List.nodup_finRange _).filter _)
    rw [← finPair_eta ((finPbList _ _)[u z]), ← finPair_eta ((finPbList _ _)[v z])]
    have h1z : finFst ((finPbList _ _)[u z]) = finFst ((finPbList _ _)[v z]) := congrFun h1 z
    have h2z : finSnd ((finPbList _ _)[u z]) = finSnd ((finPbList _ _)[v z]) := congrFun h2 z
    rw [h1z, h2z]
  pow n := 2 ^ n
  memObj n := (finMemList n).length
  mem n i := (finMemList n)[i]
  mem_mono n := fun f g h => by
    funext z
    exact list_get_inj (finMemList n) ((List.nodup_finRange _).filter _) _ _ (congrFun h z)
  classify r _ i := ⟨finClassifyBits r i _ (Nat.le_refl _), finClassifyBits_lt r i _ (Nat.le_refl _)⟩
  classifyMap r _ y :=
    listIdxOf (finPair ⟨finClassifyBits r (finFst (r y)) _ (Nat.le_refl _),
        finClassifyBits_lt r (finFst (r y)) _ (Nat.le_refl _)⟩ (finSnd (r y)))
      (finMemList _) (by
        rw [finMemList, List.mem_filter]
        refine ⟨List.mem_finRange _, ?_⟩
        rw [finFst_finPair, finSnd_finPair, finClassifyBits_testBit r (finFst (r y)) _ (Nat.le_refl _) _ (finSnd (r y)).2]
        exact decide_eq_true ⟨y, (finPair_eta (r y)).symm⟩)
  classify_comm r _ := by
    funext y
    dsimp only
    rw [listIdxOf_get]
  classify_pbLift r hr q1 q2 h z := by
    have hmem := List.getElem_mem (q2 z).2
    have hbit := (List.mem_filter.mp hmem).2
    have hq : finPair ⟨finClassifyBits r (finFst (q1 z)) _ (Nat.le_refl _),
        finClassifyBits_lt r (finFst (q1 z)) _ (Nat.le_refl _)⟩ (finSnd (q1 z)) =
        (finMemList _)[(q2 z).1] := congrFun h z
    rw [← hq, finFst_finPair, finSnd_finPair, finClassifyBits_testBit r _ _ (Nat.le_refl _) _ (finSnd (q1 z)).2] at hbit
    exact Classical.choose (of_decide_eq_true hbit)
  classify_pbLift_fst r hr q1 q2 h := by
    funext z
    have hmem := List.getElem_mem (q2 z).2
    have hbit := (List.mem_filter.mp hmem).2
    have hq : finPair ⟨finClassifyBits r (finFst (q1 z)) _ (Nat.le_refl _),
        finClassifyBits_lt r (finFst (q1 z)) _ (Nat.le_refl _)⟩ (finSnd (q1 z)) =
        (finMemList _)[(q2 z).1] := congrFun h z
    rw [← hq, finFst_finPair, finSnd_finPair, finClassifyBits_testBit r _ _ (Nat.le_refl _) _ (finSnd (q1 z)).2] at hbit
    have hspec := Classical.choose_spec (of_decide_eq_true hbit)
    exact hspec.trans (finPair_eta (q1 z))
  classify_uniq := fun {X A R} r hr χ u hu hpb => by
    funext i
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro a
    by_cases ha : a < A
    · rw [finClassifyBits_testBit r i A (Nat.le_refl A) a ha]
      cases htb : (χ i).1.testBit a
      · symm
        rw [decide_eq_false_iff_not]
        rintro ⟨y, hy⟩
        have hmem := List.getElem_mem (u y).2
        have hbit := (List.mem_filter.mp hmem).2
        have huy : (finMemList A)[(u y).1] = finPair (χ (finFst (r y))) (finSnd (r y)) := congrFun hu y
        rw [huy, hy, finFst_finPair, finSnd_finPair, finFst_finPair, finSnd_finPair] at hbit
        rw [htb] at hbit
        exact Bool.false_ne_true hbit
      · symm
        rw [decide_eq_true_iff]
        let q1 : Fin 1 → Fin (X * A) := fun _ => finPair i ⟨a, ha⟩
        let q2 : Fin 1 → Fin (finMemList A).length := fun _ =>
          listIdxOf (finPair (χ i) ⟨a, ha⟩) (finMemList A) (by
            rw [finMemList, List.mem_filter]
            refine ⟨List.mem_finRange _, ?_⟩
            rw [finFst_finPair, finSnd_finPair]
            exact htb)
        have hq : (fun z => finPair (χ (finFst (q1 z))) (finSnd (q1 z))) = fun z => (finMemList A)[q2 z] := by
          funext z
          dsimp only [q1, q2]
          rw [finFst_finPair, finSnd_finPair, listIdxOf_get]
        rcases hpb q1 q2 hq with ⟨v, hv⟩
        exact ⟨v ⟨0, Nat.zero_lt_one⟩, congrFun hv ⟨0, Nat.zero_lt_one⟩⟩
    · have hge : A ≤ a := Nat.le_of_not_lt ha
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (χ i).2 (Nat.pow_le_pow_right (by decide) hge)),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (finClassifyBits_lt r i A (Nat.le_refl A)) (Nat.pow_le_pow_right (by decide) hge))]

end OMA_mo_496986

theorem OMA.solution : type_of% @OMA.S_mo_496986.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro T A B
    exact ⟨OMA_mo_496986.expObj T A B, OMA_mo_496986.expEv T A B, OMA_mo_496986.expIncl T A B,
      OMA_mo_496986.expIncl_mono T A B, OMA_mo_496986.exp_isExponential T A B⟩
  · exact OMA_mo_496986.logicalFunctor_pres_exp
  · intro Sig F
    refine ⟨fun M => ⟨OMA_mo_496986.extendTauModel M, rfl⟩, ?_, ?_⟩
    · intro N1 N2 α
      exact ⟨OMA_mo_496986.liftTauModelIso N1 N2 α, rfl,
        fun β' hβ' T => OMA_mo_496986.liftTauModelIso_uniq N1 N2 α β' _ hβ' rfl T⟩
    · exact OMA_mo_496986.translate_mono
  · exact OMA_mo_496986.mb_equiv
  · refine ⟨OMA_mo_496986.finSetTopos, (2 : Nat), (2 : Nat), fun x => x, fun _ => ⟨0, by decide⟩, ?_⟩
    intro h
    have h1 := congrFun h ⟨1, by decide⟩
    exact absurd (congrArg Fin.val h1) (by decide)
