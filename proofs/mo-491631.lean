import OMAStatements.S_mo_491631
import Mathlib.Order.Monotone.Basic

open OMA.S_mo_491631

namespace OMA.P_mo_491631

lemma empty_le_all {I V : Type} (p : Condition I V) : p ≤ empty := by
  intro i v h
  simp [empty] at h

lemma chainGeneric {P : Type} [Preorder P] (t : P) (E : ℕ → Set P)
    (hE : ∀ n, Dense (E n)) : ∃ H, Generic (Set.range E) H ∧ t ∈ H := by
  classical
  let f : ℕ → P := fun n => Nat.rec t (fun k p => (hE k p).choose) n
  have hs (n : ℕ) : f (n+1) ∈ E n ∧ f (n+1) ≤ f n := (hE n (f n)).choose_spec
  have hm : Antitone f := antitone_nat_of_succ_le fun n => (hs n).2
  let H : Set P := {p | ∃ n, f n ≤ p}
  have ht : t ∈ H := ⟨0, le_rfl⟩
  refine ⟨H, ⟨⟨t, ht⟩, ?_, ?_, ?_⟩, ht⟩
  · rintro p q ⟨n, hn⟩ hpq
    exact ⟨n, hn.trans hpq⟩
  · rintro p q ⟨n, hn⟩ ⟨m, hmq⟩
    exact ⟨f (max n m), ⟨max n m, le_rfl⟩,
      (hm (le_max_left n m)).trans hn, (hm (le_max_right n m)).trans hmq⟩
  · rintro D ⟨n, rfl⟩
    exact ⟨f (n+1), (hs n).1, ⟨n+1, le_rfl⟩⟩

lemma collapse : CollapseClaim := by
  classical
  intro A B _ ι b hb Γ hΓ h0
  let t : Condition ℕ B := ⟨fun i => if i = 0 then some b else none, by simp⟩
  have ht : t.value 0 = some b := by simp [t]
  have incompatible (p : Condition ℕ A) (hp : p ∈ Decides 0) :
      ¬ Compatible t (includeValues ι p) := by
    rintro ⟨r, hrt, hrp⟩
    cases hv : p.value 0 with
    | none => exact hp hv
    | some a =>
      have h1 := hrt 0 b ht
      have h2 := hrp 0 (ι a) (by simp [includeValues, hv])
      rw [h1] at h2
      exact hb a (Option.some.inj h2).symm
  have noWeak : ¬ WeakMaster (includeValues ι) Γ t := by
    intro hw
    obtain ⟨p, hp, hc⟩ := hw _ h0
    exact incompatible p hp hc
  refine ⟨t, ht, empty_le_all t, ?_, noWeak, ?_, chainGeneric t⟩
  · intro D hD
    obtain ⟨p, hp, _⟩ := hΓ D hD empty
    exact ⟨p, hp, includeValues ι p, empty_le_all _, le_rfl⟩
  · intro Δ H hH htH
    have noMap : ¬ ∃ G, Generic Γ G ∧ Set.MapsTo (includeValues ι) G H := by
      rintro ⟨G, hG, hmap⟩
      obtain ⟨p, hp, hpG⟩ := hG.2.2.2 _ h0
      obtain ⟨r, _, hr, hr'⟩ := hH.2.2.1 htH (hmap hpG)
      exact incompatible p hp ⟨r, hr, hr'⟩
    exact ⟨fun hg => noMap ⟨_, hg, fun _ h => h⟩, noMap⟩

lemma repaired : RepairedClaim := by
  intro P Q _ _ hP j Γ Δ q H hj href htest hmaster htransfer hH hq
  have meetD (D : Set P) (hD : D ∈ Γ) : (D ∩ j ⁻¹' H).Nonempty := by
    obtain ⟨r, hrD, hrH⟩ := hH.2.2.2 _ (htransfer D hD)
    obtain ⟨s, _, hs, hs'⟩ := hH.2.2.1 hrH hq
    rcases hrD with hn | ⟨p, hp, hrp⟩
    · exact (hn ⟨s, hs, hs'⟩).elim
    · exact ⟨p, hp, hH.2.1 hrH hrp⟩
  constructor
  · intro D hD r
    by_cases h : Compatible r q
    · obtain ⟨s, hs, hs'⟩ := h
      obtain ⟨p, hp, u, hu, hu'⟩ := hmaster s hs' D hD
      exact ⟨u, Or.inr ⟨p, hp, hu'⟩, hu.trans hs⟩
    · exact ⟨r, Or.inl h, le_rfl⟩
  · refine ⟨?_, ?_, ?_, meetD⟩
    · obtain ⟨a⟩ := hP
      obtain ⟨p, _, hp⟩ := meetD _ (htest a a)
      exact ⟨p, hp⟩
    · intro a b ha hab
      exact hH.2.1 ha (hj hab)
    · intro a b ha hb
      obtain ⟨p, hp, hpH⟩ := meetD _ (htest a b)
      rcases hp with hn | hn | hab
      · obtain ⟨r, _, hr, hr'⟩ := hH.2.2.1 hpH ha
        exact (hn (href p a ⟨r, hr, hr'⟩)).elim
      · obtain ⟨r, _, hr, hr'⟩ := hH.2.2.1 hpH hb
        exact (hn (href p b ⟨r, hr, hr'⟩)).elim
      · exact ⟨p, hpH, hab.1, hab.2⟩

lemma cohen : CohenClaim := by
  intro I J _ _ Γ Δ hΓ hdec hΔ
  constructor
  · intro q
    refine ⟨?_, ?_⟩
    · intro r _ D hD
      obtain ⟨p, hp, hpr⟩ := hΓ D hD r.1
      exact ⟨p, hp, (p, r.2), ⟨hpr, le_rfl⟩, ⟨le_rfl, empty_le_all _⟩⟩
    · intro hs
      obtain ⟨i, _, hi⟩ := Set.infinite_univ.exists_notMem_finite q.1.finite
      obtain ⟨p, hp, hqp⟩ := hs _ (hdec i)
      cases hv : p.value i with
      | none => exact hp hv
      | some v => exact hi (by simp [hqp.1 i v hv])
  · intro H hH
    have proj (r : Condition I Bool × Condition J Bool) (hr : r ∈ H) :
        cohenMap (J := J) r.1 ∈ H := hH.2.1 hr ⟨le_rfl, empty_le_all _⟩
    refine ⟨⟨?_, ?_, ?_, ?_⟩, fun _ h => h⟩
    · obtain ⟨r, hr⟩ := hH.1
      exact ⟨r.1, proj r hr⟩
    · intro a b ha hab
      exact hH.2.1 ha ⟨hab, le_rfl⟩
    · intro a b ha hb
      obtain ⟨r, hr, hra, hrb⟩ := hH.2.2.1 ha hb
      exact ⟨r.1, proj r hr, hra.1, hrb.1⟩
    · intro D hD
      obtain ⟨r, hrD, hrH⟩ := hH.2.2.2 _ (hΔ D hD)
      exact ⟨r.1, hrD, proj r hrH⟩

lemma lifting : LiftingClaim := by
  classical
  intro P Q NameM NameN Mext Next Formula M N j jName G H eqF negF gM gN
    heM heN hnM hnN htM htN hf hmap hg
  have preserve n φ v : M.holds n φ (M.eval ∘ v) ↔
      N.holds n φ (N.eval ∘ (jName ∘ v)) := by
    have forward (ψ : Formula n) : M.holds n ψ (M.eval ∘ v) →
        N.holds n ψ (N.eval ∘ (jName ∘ v)) := by
      intro h
      obtain ⟨p, hp, hfp⟩ := (htM n ψ v).mp h
      exact (htN n ψ _).mpr ⟨j p, hmap hp, (hf n ψ v p).mp hfp⟩
    refine ⟨forward φ, ?_⟩
    intro h
    by_contra hm
    exact ((hnN n φ _).mp (forward _ ((hnM n φ _).mpr hm))) h
  have well (a b : NameM) (h : M.eval a = M.eval b) : N.eval (jName a) = N.eval (jName b) := by
    let v : Fin 2 → NameM := ![a,b]
    have h' := (heM (M.eval ∘ v)).mpr (by simpa [v, Function.comp_def] using h)
    have := (heN _).mp ((preserve 2 eqF v).mp h')
    simpa [v, Function.comp_def] using this
  let s : Mext → NameM := fun x => (M.onto x).choose
  have hs (x : Mext) : M.eval (s x) = x := (M.onto x).choose_spec
  let k : Mext → Next := fun x => N.eval (jName (s x))
  have hk (a : NameM) : k (M.eval a) = N.eval (jName a) := well _ _ (hs _)
  refine ⟨k, hk, by rw [hk, hg], ?_⟩
  intro n φ v
  have hv : M.eval ∘ (s ∘ v) = v := funext fun i => hs _
  have hv' : N.eval ∘ (jName ∘ (s ∘ v)) = k ∘ v := rfl
  calc
    M.holds n φ v ↔ M.holds n φ (M.eval ∘ (s ∘ v)) := by rw [hv]
    _ ↔ N.holds n φ (N.eval ∘ (jName ∘ (s ∘ v))) := preserve _ _ _
    _ ↔ N.holds n φ (k ∘ v) := by rw [hv']

end OMA.P_mo_491631

theorem OMA.solution : type_of% @OMA.S_mo_491631.main :=
  ⟨OMA.P_mo_491631.collapse, OMA.P_mo_491631.repaired, OMA.P_mo_491631.cohen,
    OMA.P_mo_491631.lifting⟩
