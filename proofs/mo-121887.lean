import OMAStatements.S_mo_121887

open OMA.S_mo_121887

namespace OMA

private theorem singletonCode {M A : Type} {e : M → M → Prop} {p : M → M → M}
    (h : ZF e p) {k : A → M} (hk : Function.Injective k) (a : A) :
    internal e k (fun x => x = a) := by
  refine ⟨p (k a) (k a), fun x => ?_⟩
  rw [h.2.2.2.1, or_self]
  exact hk.eq_iff

private theorem productCode {M A : Type} {e : M → M → Prop} {p : M → M → M}
    [CommRing A] (h : ZF e p) {k : A → M} (hk : ringCode e p k)
    {P Q : A → Prop} (hp : internal e k P) (hq : internal e k Q) :
    internal e k (fun t => ∃ u v, ¬P u ∧ ¬Q v ∧ u * v = t) := by
  obtain ⟨c, hc⟩ := hk.2.1
  obtain ⟨g, hg⟩ := hk.2.2.2
  obtain ⟨i, hi⟩ := hp
  obtain ⟨j, hj⟩ := hq
  let F : M × Unit → Prop := fun a =>
    ∃ v u, (e u c ∧ ¬e u i) ∧ (e v c ∧ ¬e v j) ∧
      e (opair p (opair p u v) a.1) g
  have U : Term p (fun a : M × M × M × Unit => a.1) := .top
  have V : Term p (fun a : M × M × M × Unit => a.2.1) := .pop .top
  have T : Term p (fun a : M × M × M × Unit => a.2.2.1) := .pop (.pop .top)
  have pairTerm {B : Type} {f g : B → M} (hf : Term p f) (hg : Term p g) :
      Term p (fun a => opair p (f a) (g a)) :=
    .pair (.pair hf hf) (.pair hf hg)
  have hF : Formula e p F :=
    .ex (.ex (.and
      (.and (.mem U (.const c)) (.neg (.mem U (.const i))))
      (.and (.and (.mem V (.const c)) (.neg (.mem V (.const j))))
        (.mem (pairTerm (pairTerm U V) T) (.const g)))))
  obtain ⟨s, hs⟩ := h.1 F hF c
  refine ⟨s, fun t => ?_⟩
  rw [hs]
  change (e (k t) c ∧ ∃ v u, (e u c ∧ ¬e u i) ∧ (e v c ∧ ¬e v j) ∧
    e (opair p (opair p u v) (k t)) g) ↔ ∃ u v, ¬P u ∧ ¬Q v ∧ u * v = t
  constructor
  · rintro ⟨_, v, u, ⟨hu, hui⟩, ⟨hv, hvj⟩, huv⟩
    obtain ⟨u, rfl⟩ := (hc _).mp hu
    obtain ⟨v, rfl⟩ := (hc _).mp hv
    exact ⟨u, v, fun hu => hui ((hi _).mpr hu), fun hv => hvj ((hj _).mpr hv),
      (hg _ _ _).mp huv⟩
  · rintro ⟨u, v, hu, hv, rfl⟩
    exact ⟨(hc _).mpr ⟨_, rfl⟩, k v, k u,
      ⟨(hc _).mpr ⟨_, rfl⟩, fun hu' => hu ((hi _).mp hu')⟩,
      ⟨(hc _).mpr ⟨_, rfl⟩, fun hv' => hv ((hj _).mp hv')⟩,
      (hg _ _ _).mpr rfl⟩

private theorem criterion {M : Type} {e : M → M → Prop} {p : M → M → M}
    (h : ZF e p) (pit : PIT e p) : spectrumCriterion e p := by
  classical
  intro A _ _ k hk
  constructor
  · intro hz P Q hp hq hne
    by_contra hsep
    let S : A → Prop := fun t => ∃ u v, ¬P u ∧ ¬Q v ∧ u * v = t
    have hS : internal e k S := productCode h hk hp.1 hq.1
    have hmul : ∀ x y, S x → S y → S (x * y) := by
      rintro _ _ ⟨u, v, hu, hv, rfl⟩ ⟨a, b, ha, hb, rfl⟩
      exact ⟨u * a, v * b, fun z => (hp.2.2.2 _ _ z).elim hu ha,
        fun z => (hq.2.2.2 _ _ z).elim hv hb, (mul_mul_mul_comm _ _ _ _).symm⟩
    have h0 : ¬S 0 := by
      rintro ⟨u, v, hu, hv, huv⟩
      exact hsep ⟨u, v, hu, hv, fun T ht =>
        ht.2.2.2 _ _ (huv.symm ▸ ht.2.1.1)⟩
    have hI : idealSet (fun x : A => x = 0) := by
      refine ⟨rfl, ?_, ?_⟩
      · rintro _ _ rfl rfl
        exact zero_add 0
      · rintro _ y rfl
        exact mul_zero y
    obtain ⟨T, ht, _, hav⟩ :=
      pit A k hk (fun x => x = 0) S (singletonCode h hk.1 0) hI hS
        ⟨1, 1, hp.2.2.1, hq.2.2.1, one_mul 1⟩ hmul
        (fun _ hx => hx.symm ▸ h0)
    have hTP : ∀ x, T x → P x := by
      intro x hx
      by_contra hn
      exact hav x hx ⟨x, 1, hn, hq.2.2.1, mul_one x⟩
    have hTQ : ∀ x, T x → Q x := by
      intro x hx
      by_contra hn
      exact hav x hx ⟨1, x, hp.2.2.1, hn, one_mul x⟩
    have hPT := hz T ht P hp.1 hp.2.1 hp.2.2.1 hTP
    have hQT := hz T ht Q hq.1 hq.2.1 hq.2.2.1 hTQ
    exact hne (fun x => ⟨fun hx => hTQ x (hPT x hx), fun hx => hTP x (hQT x hx)⟩)
  · intro hh P hp I hi hid hi1 hPI x hx
    obtain ⟨Q, hq, hIQ, _⟩ :=
      pit A k hk I (fun y => y = 1) hi hid (singletonCode h hk.1 1) rfl
        (by rintro _ _ rfl rfl; exact one_mul 1)
        (by rintro _ hy rfl; exact hi1 hy)
    by_contra hn
    have hPQ : ¬∀ y, P y ↔ Q y := fun he => hn ((he x).mpr (hIQ x hx))
    obtain ⟨a, b, ha, hb, hab⟩ := hh P Q hp hq hPQ
    exact (hab P hp).elim ha (fun hpb => hb (hIQ b (hPI b hpb)))

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_121887.main := by
  refine ⟨fun _ _ _ hz hp => OMA.criterion hz hp, ?_⟩
  rintro ⟨U, E, pair, hz, hp, hn⟩
  exact ⟨U, E, pair, hz, OMA.criterion hz hp, hn⟩
