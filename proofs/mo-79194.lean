import OMAStatements.S_mo_79194
import Mathlib.Algebra.Ring.Int.Defs

-- Credit: @pankajarm

open OMA.S_mo_79194

namespace OMA.P_mo_79194

lemma chartBase {E B V : Type} {p : E → B} {U : Set B}
    {φ : {e : E // p e ∈ U} → U × V} {ψ : U × V → {e : E // p e ∈ U}}
    (r : ∀ y, φ (ψ y) = y) (b : ∀ x, (φ x).1.1 = p x.1) (y : U × V) :
    p (ψ y).1 = y.1.1 := by rw [← b, r]

lemma productChart {E D B V W : Type}
    [TopologicalSpace E] [TopologicalSpace D] [TopologicalSpace B]
    [TopologicalSpace V] [TopologicalSpace W]
    {p : E → B} {q : D → B} {U T : Set B}
    {φ : {e : E // p e ∈ U} → U × V} {ψ : U × V → {e : E // p e ∈ U}}
    {χ : {d : D // q d ∈ T} → T × W} {ω : T × W → {d : D // q d ∈ T}}
    (cp : Continuous p) (cφ : Continuous φ) (cψ : Continuous ψ)
    (lφ : ∀ x, ψ (φ x) = x) (rφ : ∀ y, φ (ψ y) = y) (bφ : ∀ x, (φ x).1.1 = p x.1)
    (cχ : Continuous χ) (cω : Continuous ω)
    (lχ : ∀ x, ω (χ x) = x) (rχ : ∀ y, χ (ω y) = y) (bχ : ∀ x, (χ x).1.1 = q x.1) :
    ∃ (A : {x : PullbackSpace p q // pullbackProj x ∈ U ∩ T} → (U ∩ T : Set B) × (V × W))
      (Z : (U ∩ T : Set B) × (V × W) → {x : PullbackSpace p q // pullbackProj x ∈ U ∩ T}),
      Continuous A ∧ Continuous Z ∧ (∀ x, Z (A x) = x) ∧ (∀ y, A (Z y) = y) ∧
      (∀ x, (A x).1.1 = pullbackProj x.1) ∧
      ∀ y, (Z y).1.1 = ((ψ (⟨y.1.1, y.1.2.1⟩, y.2.1)).1, (ω (⟨y.1.1, y.1.2.2⟩, y.2.2)).1) := by
  let A := fun x : {x : PullbackSpace p q // pullbackProj x ∈ U ∩ T} =>
    ((⟨pullbackProj x.1, x.2⟩ : (U ∩ T : Set B)), (φ ⟨x.1.1.1, x.2.1⟩ |>.2,
      χ ⟨x.1.1.2, x.1.2 ▸ x.2.2⟩ |>.2))
  let Z := fun y : (U ∩ T : Set B) × (V × W) =>
    let e := ψ (⟨y.1.1, y.1.2.1⟩, y.2.1)
    let d := ω (⟨y.1.1, y.1.2.2⟩, y.2.2)
    (⟨⟨(e.1, d.1), (chartBase rφ bφ _).trans (chartBase rχ bχ (⟨y.1.1, y.1.2.2⟩, y.2.2)).symm⟩,
      show p e.1 ∈ U ∩ T from (chartBase rφ bφ _).symm ▸ y.1.2⟩ :
      {x : PullbackSpace p q // pullbackProj x ∈ U ∩ T})
  refine ⟨A, Z, ?_, ?_, ?_, ?_, fun _ => rfl, fun _ => rfl⟩
  · dsimp [A, pullbackProj]; fun_prop
  · dsimp [Z]; fun_prop
  · intro x
    apply Subtype.ext; apply Subtype.ext; apply Prod.ext
    · change (ψ (⟨p x.1.1.1, _⟩, (φ ⟨x.1.1.1, _⟩).2)).1 = _
      have h : (⟨p x.1.1.1, x.2.1⟩ : U) = (φ ⟨x.1.1.1, x.2.1⟩).1 :=
        Subtype.ext (bφ ⟨x.1.1.1, x.2.1⟩).symm
      rw [h, Prod.mk.eta, lφ]
    · change (ω (⟨p x.1.1.1, _⟩, (χ ⟨x.1.1.2, _⟩).2)).1 = _
      have h : (⟨p x.1.1.1, x.2.2⟩ : T) = (χ ⟨x.1.1.2, x.1.2 ▸ x.2.2⟩).1 :=
        Subtype.ext (x.1.2.trans (bχ ⟨x.1.1.2, x.1.2 ▸ x.2.2⟩).symm)
      rw [h, Prod.mk.eta, lχ]
  · intro y
    apply Prod.ext
    · exact Subtype.ext (chartBase rφ bφ _)
    · apply Prod.ext
      · exact congrArg Prod.snd (rφ (⟨y.1.1, y.1.2.1⟩, y.2.1))
      · have hr := congrArg Prod.snd (rχ (⟨y.1.1, y.1.2.2⟩, y.2.2))
        exact hr

lemma universal {X Y Z T : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace T]
    {f : X → Z} {g : Y → Z} (a : T → X) (b : T → Y)
    (ha : Continuous a) (hb : Continuous b) (h : ∀ t, f (a t) = g (b t)) :
    ∃! k : T → PullbackSpace f g, Continuous k ∧
      (∀ t, (k t).1.1 = a t) ∧ (∀ t, (k t).1.2 = b t) := by
  refine ⟨fun t => ⟨(a t, b t), h t⟩, ⟨by fun_prop, fun _ => rfl, fun _ => rfl⟩, ?_⟩
  intro k hk
  exact funext fun t => Subtype.ext (Prod.ext (hk.2.1 t) (hk.2.2 t))

lemma obstruction {K : Type} [CommRing K] [TopologicalSpace K]
    (hne : (0 : K) ≠ 1) (hz : ∀ x y : K, x * y = 0 → x = 0 ∨ y = 0)
    (ho : ¬ IsOpen ({(0 : K)} : Set K)) (F : Type) [TopologicalSpace F] :
    ¬ IsLocTrivBundle (F := F)
      (fun q : PullbackSpace (fun p : K × K => (p.1, p.1 * p.2))
                            (fun p : K × Unit => (p.1, 0)) => q.1.1.1) := by
  intro h
  obtain ⟨U, hU, h0, φ, ψ, _, _, l, r, b⟩ := h.2 0
  obtain ⟨a, ha, hna⟩ : ∃ a ∈ U, a ≠ 0 := by
    by_contra! H
    apply ho
    convert hU using 1
    ext x
    exact ⟨fun e => (Set.mem_singleton_iff.mp e).symm ▸ h0, fun e => H x e⟩
  let x (v : K) := (⟨⟨((0, v), (0, ())), by simp⟩, h0⟩ :
    {q : PullbackSpace (fun p : K × K => (p.1, p.1 * p.2))
      (fun p : K × Unit => (p.1, 0)) // q.1.1.1 ∈ U})
  have fiber (u v : F) : u = v := by
    have unique (w : F) : (ψ (⟨a, ha⟩, w)).1.1 = ((a, 0), (a, ())) := by
      have he := (ψ (⟨a, ha⟩, w)).1.2
      have hb := chartBase r b (⟨a, ha⟩, w)
      exact Prod.ext (Prod.ext hb ((hz _ _ (congrArg Prod.snd he)).resolve_left (hb ▸ hna)))
        (Prod.ext ((congrArg Prod.fst he).symm.trans hb) (Subsingleton.elim _ _))
    exact congrArg Prod.snd ((r _).symm.trans ((congrArg φ
      (Subtype.ext (Subtype.ext ((unique u).trans (unique v).symm)))).trans (r _)))
  have he : φ (x 0) = φ (x 1) :=
    Prod.ext (Subtype.ext ((b (x 0)).trans (b (x 1)).symm)) (fiber _ _)
  exact hne (congrArg (fun e => e.1.1.1.2) ((l _).symm.trans ((congrArg ψ he).trans (l _))))

end OMA.P_mo_79194

open OMA.P_mo_79194

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_79194.main := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro M₁ M₂ N F₁ F₂ _ _ _ _ _ p q hp hq
    refine ⟨⟨hp.1.comp (continuous_fst.comp continuous_subtype_val), ?_⟩, fun T _ => universal⟩
    intro n
    obtain ⟨U, hU, hn, φ, ψ, cφ, cψ, lφ, rφ, bφ⟩ := hp.2 n
    obtain ⟨V, hV, hm, χ, ω, cχ, cω, lχ, rχ, bχ⟩ := hq.2 n
    obtain ⟨A, Z, ca, cz, l, r, b, _⟩ :=
      productChart hp.1 cφ cψ lφ rφ bφ cχ cω lχ rχ bχ
    exact ⟨U ∩ V, hU.inter hV, ⟨hn, hm⟩, A, Z, ca, cz, l, r, b⟩
  · intro E₁ B₁ E₂ B₂ N L _ _ _ _ _ _ p₁ p₂ pN f₁ fB₁ f₂ fB₂ hf₁ hf₂ cp₁ cp₂
    refine ⟨by unfold bundlePullbackProj; fun_prop, ?_⟩
    intro W C _ _ q g₁ gB₁ g₂ gB₂ h₁ h₂ ht hb
    obtain ⟨a, ⟨ca, a₁, a₂⟩, ua⟩ := universal g₁ g₂ h₁.1 h₂.1 ht
    obtain ⟨b, ⟨cb, b₁, b₂⟩, ub⟩ := universal gB₁ gB₂ h₁.2.1 h₂.2.1 hb
    refine ⟨(a, b), ⟨⟨ca, cb, ?_⟩, a₁, a₂, b₁, b₂⟩, ?_⟩
    · intro w
      apply Subtype.ext; apply Prod.ext
      · exact (congrArg p₁ (a₁ w)).trans ((h₁.2.2 w).trans (b₁ _).symm)
      · exact (congrArg p₂ (a₂ w)).trans ((h₂.2.2 w).trans (b₂ _).symm)
    · rintro ⟨x, y⟩ ⟨⟨cx, cy, _⟩, x₁, x₂, y₁, y₂⟩
      exact Prod.ext (ua x ⟨cx, x₁, x₂⟩) (ub y ⟨cy, y₁, y₂⟩)
  · intro K _ _ hne hz cm ho
    exact ⟨⟨by fun_prop, continuous_id, fun _ => rfl⟩,
      ⟨by fun_prop, continuous_id, fun _ => rfl⟩, obstruction hne hz ho⟩
  · refine ⟨Int, inferInstance, ⊤, zero_ne_one, fun x y h => mul_eq_zero.mp h, continuous_top, ?_⟩
    intro h
    rcases (TopologicalSpace.isOpen_top_iff _).mp h with h | h
    · have : (0 : Int) ∈ (∅ : Set Int) := h ▸ Set.mem_singleton 0
      exact this
    · have : (1 : Int) ∈ ({0} : Set Int) := h.symm ▸ Set.mem_univ 1
      exact one_ne_zero (Set.mem_singleton_iff.mp this)
  · classical
    intro K _ E₁ B₁ E₂ B₂ N L V W D _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      p z a s q w d t pN zN aN sN f g j k h₁ hq h₂
    obtain ⟨⟨⟨cf, cg, fg⟩, fz, fa, fs⟩, ⟨cp, zp, ap, sp, _⟩, _, split⟩ := h₁
    obtain ⟨⟨cj, ck, jk⟩, jz, ja, js⟩ := h₂
    obtain ⟨cq, zq, aq, sq, local₂⟩ := hq
    let P := bundlePullbackProj fg jk
    let addP (x y : PullbackSpace f j) :=
      if h : P x = P y then pullbackAdd a d aN fa ja x y
        (congrArg (fun b => b.1.1) h) (congrArg (fun b => b.1.2) h) else x
    have add_eq (x y) (h₁ : p x.1.1 = p y.1.1) (h₂ : q x.1.2 = q y.1.2) :
        addP x y = pullbackAdd a d aN fa ja x y h₁ h₂ := by
      have h : P x = P y := Subtype.ext (Prod.ext h₁ h₂)
      simp [addP, h]
    refine ⟨addP, add_eq, ?_⟩
    refine ⟨(cp.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (cq.comp (continuous_snd.comp continuous_subtype_val)) |>.subtype_mk _,
      fun b => Subtype.ext (Prod.ext (zp _) (zq _)), ?_,
      fun c x => Subtype.ext (Prod.ext (sp c x.1.1) (sq c x.1.2)), ?_⟩
    · intro x y h
      have h₁ := congrArg (fun b => b.1.1) h
      have h₂ := congrArg (fun b => b.1.2) h
      change P (addP x y) = P x
      rw [add_eq x y h₁ h₂]
      exact Subtype.ext (Prod.ext (ap _ _ h₁) (aq _ _ h₂))
    · intro b
      obtain ⟨U, R, hU, bu, hR, _, hm, φ, ψ, θ, η, cφ, cψ, lφ, rφ, bφ, zφ, aφ, sφ,
        cθ, cη, lθ, rθ, bθ, zθ, aθ, sθ, compat⟩ := split b.1.1
      obtain ⟨T, hT, bt, χ, ω, cχ, cω, lχ, rχ, bχ, zχ, aχ, sχ⟩ := local₂ b.1.2
      let S : Set (PullbackSpace g k) := {b | b.1.1 ∈ U ∧ b.1.2 ∈ T}
      have hS : IsOpen S := (hU.preimage (by fun_prop)).inter (hT.preimage (by fun_prop))
      let u (y : S) : U := ⟨y.1.1.1, y.2.1⟩
      let v (y : S) : T := ⟨y.1.1.2, y.2.2⟩
      let r (y : S) : R := ⟨g (u y).1, hm _ (u y).2⟩
      let J (y : S) (e : D) : V := (θ ⟨j (ω (v y, e)).1, by
        rw [jk, chartBase rχ bχ _, ← y.1.2]; exact (r y).2⟩).2
      have matchN (y : S) (e : D) : (η (r y, J y e)).1 = j (ω (v y, e)).1 := by
        let n : {n : N // pN n ∈ R} := ⟨j (ω (v y, e)).1, by
          rw [jk, chartBase rχ bχ _, ← y.1.2]; exact (r y).2⟩
        have he : (r y, J y e) = θ n := Prod.ext (Subtype.ext (by
          rw [bθ, jk, chartBase rχ bχ _]; exact y.1.2)) rfl
        rw [he, lθ]
      have injN (y : S) {x x' : V} (h : (η (r y, x)).1 = (η (r y, x')).1) : x = x' :=
        congrArg Prod.snd ((rθ _).symm.trans ((congrArg θ (Subtype.ext h)).trans (rθ _)))
      have Jz (y : S) : J y 0 = 0 := by
        apply injN y
        rw [matchN, zχ, jz, zθ]
        exact congrArg zN y.1.2.symm
      have Ja (y : S) (x x' : D) : J y (x + x') = J y x + J y x' := by
        apply injN y
        rw [matchN, aθ, matchN, matchN, aχ, ja]
        exact (chartBase rχ bχ (v y, x)).trans (chartBase rχ bχ (v y, x')).symm
      have Js (y : S) (c : K) (x : D) : J y (c • x) = c • J y x := by
        apply injN y
        rw [matchN, sθ, matchN, sχ, js]
      let A (x : {x : PullbackSpace f j // P x ∈ S}) : S × (W × D) :=
        (⟨P x.1, x.2⟩, ((φ ⟨x.1.1.1, x.2.1⟩).2.2, (χ ⟨x.1.1.2, x.2.2⟩).2))
      let Z (y : S × (W × D)) : {x : PullbackSpace f j // P x ∈ S} :=
        let e := ψ (u y.1, (J y.1 y.2.2, y.2.1))
        let e' := ω (v y.1, y.2.2)
        ⟨⟨(e.1, e'.1), (compat _ _).trans (matchN _ _)⟩, e.2, e'.2⟩
      have proj (y) : P (Z y).1 = y.1.1 :=
        Subtype.ext (Prod.ext (chartBase rφ bφ _) (chartBase rχ bχ _))
      refine ⟨S, hS, ⟨bu, bt⟩, A, Z, ?_, ?_, ?_, ?_, fun _ => rfl, ?_, ?_, ?_⟩
      · dsimp [A, P, bundlePullbackProj]; fun_prop
      · dsimp [Z, J, u, v]; fun_prop
      · intro x
        let y := (A x).1
        let e := (⟨x.1.1.1, x.2.1⟩ : {e : E₁ // p e ∈ U})
        let e' := (⟨x.1.1.2, x.2.2⟩ : {e : E₂ // q e ∈ T})
        have hu : u y = (φ e).1 := Subtype.ext (bφ e).symm
        have hv : (v y, (χ e').2) = χ e' := Prod.ext (Subtype.ext (bχ e').symm) rfl
        have hn : J y (χ e').2 = (φ e).2.1 := by
          apply injN y
          rw [matchN, hv, lχ]
          have h := compat (u y) (φ e).2
          rw [show (u y, (φ e).2) = φ e from Prod.ext hu rfl, lφ] at h
          exact x.1.2.symm.trans h
        apply Subtype.ext; apply Subtype.ext; apply Prod.ext
        · have harg : (u y, (J y (χ e').2, (φ e).2.2)) = φ e :=
            Prod.ext hu (Prod.ext hn rfl)
          exact congrArg Subtype.val ((congrArg ψ harg).trans (lφ e))
        · exact congrArg Subtype.val ((congrArg ω hv).trans (lχ e'))
      · intro y
        apply Prod.ext
        · exact Subtype.ext (proj y)
        · apply Prod.ext
          · exact congrArg (fun a => a.2.2) (rφ (u y.1, (J y.1 y.2.2, y.2.1)))
          · have hr := congrArg Prod.snd (rχ (v y.1, y.2.2))
            exact hr
      · intro y
        apply Subtype.ext
        change ((ψ (u y, (J y 0, 0))).1, (ω (v y, 0)).1) = _
        rw [Jz]
        exact Prod.ext (zφ _) (zχ _)
      · intro y x x'
        have he := (proj (y, x)).trans (proj (y, x')).symm
        rw [add_eq _ _ (congrArg (fun b => b.1.1) he) (congrArg (fun b => b.1.2) he)]
        apply Subtype.ext
        change ((ψ (u y, (J y (x.2 + x'.2), x.1 + x'.1))).1, (ω (v y, x.2 + x'.2)).1) = _
        rw [Ja]
        exact Prod.ext (aφ (u y) (J y x.2, x.1) (J y x'.2, x'.1)) (aχ (v y) x.2 x'.2)
      · intro y c x
        apply Subtype.ext
        change ((ψ (u y, (J y (c • x.2), c • x.1))).1, (ω (v y, c • x.2)).1) = _
        rw [Js]
        exact Prod.ext (sφ (u y) c (J y x.2, x.1)) (sχ (v y) c x.2)
  · classical
    intro K _ M₁ M₂ N L V₁ V₂ _ _ _ _ _ _ _ _ _ p z a s q w d t pN hp hq
    obtain ⟨cp, zp, ap, sp, lp⟩ := hp
    obtain ⟨cq, zq, aq, sq, lq⟩ := hq
    let P := pullbackProj (f := p) (g := q)
    let addW (x y : PullbackSpace p q) : PullbackSpace p q :=
      if h : P x = P y then
        ⟨(a x.1.1 y.1.1, d x.1.2 y.1.2), (ap _ _ h).trans
          (x.2.trans (aq _ _ (x.2.symm.trans (h.trans y.2))).symm)⟩ else x
    have addW_eq (x y) (h : P x = P y) :
        (addW x y).1 = (a x.1.1 y.1.1, d x.1.2 y.1.2) := by simp [addW, h]
    refine ⟨⟨addW, addW_eq, ?_⟩, ?_⟩
    · refine ⟨cp.comp (continuous_fst.comp continuous_subtype_val), zp, ?_, fun c x => sp c x.1.1, ?_⟩
      · intro x y h
        change p (addW x y).1.1 = P x
        rw [addW_eq _ _ h]; exact ap _ _ h
      · intro n
        obtain ⟨U, hU, hn, φ, ψ, cφ, cψ, lφ, rφ, bφ, zφ, aφ, sφ⟩ := lp n
        obtain ⟨V, hV, hm, χ, ω, cχ, cω, lχ, rχ, bχ, zχ, aχ, sχ⟩ := lq n
        obtain ⟨A, Z, ca, cz, l, r, b, e⟩ :=
          productChart cp cφ cψ lφ rφ bφ cχ cω lχ rχ bχ
        refine ⟨U ∩ V, hU.inter hV, ⟨hn, hm⟩, A, Z, ca, cz, l, r, b, ?_, ?_, ?_⟩
        · intro u
          apply Subtype.ext
          rw [e]
          exact Prod.ext (zφ _) (zχ _)
        · intro u v₁ v₂
          apply Subtype.ext
          rw [e, addW_eq]
          · simp only [e]
            exact Prod.ext (aφ _ _ _) (aχ _ _ _)
          · change p (Z (u, v₁)).1.1.1 = p (Z (u, v₂)).1.1.1
            simp only [e]
            exact (chartBase rφ bφ (⟨u.1, u.2.1⟩, v₁.1)).trans
              (chartBase rφ bφ (⟨u.1, u.2.1⟩, v₂.1)).symm
        · intro u c v
          apply Subtype.ext
          rw [e]
          change _ = (s c (Z (u, v)).1.1.1, t c (Z (u, v)).1.1.2)
          rw [e]
          exact Prod.ext (sφ _ _ _) (sχ _ _ _)
    · intro ℓ n₁ n₂ hn₁ hn₂ hne ⟨o, ho⟩
      let x (n : N) (h : pN n = ℓ) : {q' : PullbackSpace p q // pN (P q') = ℓ} :=
        ⟨whitneyZero z w zp zq n, by change pN (p (z n)) = ℓ; rw [zp, h]⟩
      have h := congrArg P ((ho (x n₁ hn₁)).trans (ho (x n₂ hn₂)).symm)
      change p (s 0 (z n₁)) = p (s 0 (z n₂)) at h
      rw [sp, sp, zp, zp] at h
      exact hne h
