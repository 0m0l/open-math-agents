import OMAStatements.S_mo_491631

namespace OMA.P_mo_491631

open OMA.S_mo_491631

private theorem le_empty {I V : Type} (p : Condition I V) : p ≤ empty := by
  intro i v h
  cases h

private theorem sequence_generic {P : Type} [Preorder P] (E : ℕ → Set P)
    (hE : ∀ n, Dense (E n)) (t : P) :
    ∃ H, Generic (Set.range E) H ∧ t ∈ H := by
  classical
  choose step hstepMem hstepLe using hE
  let chain : ℕ → P := Nat.rec t (fun n p ↦ step n p)
  have hchain : Antitone chain := antitone_nat_of_succ_le (fun n ↦ hstepLe n (chain n))
  let H : Set P := {p | ∃ n, chain n ≤ p}
  have ht : t ∈ H := ⟨0, le_rfl⟩
  refine ⟨H, ⟨⟨t, ht⟩, ?_, ?_, ?_⟩, ht⟩
  · rintro p q ⟨n, hn⟩ hpq
    exact ⟨n, hn.trans hpq⟩
  · rintro p q ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨chain (max m n), ⟨max m n, le_rfl⟩, ?_, ?_⟩
    · exact (hchain (le_max_left m n)).trans hm
    · exact (hchain (le_max_right m n)).trans hn
  · rintro D ⟨n, rfl⟩
    exact ⟨chain (n + 1), hstepMem n (chain n), ⟨n + 1, le_rfl⟩⟩

private theorem collapse : CollapseClaim := by
  intro A B _ ι b hb Γ hΓ hDecide
  let t : Condition ℕ B :=
    ⟨fun i ↦ if i = 0 then some b else none, (Set.finite_singleton 0).subset (by
      intro i hi
      by_contra hh
      exact hi (if_neg (by simpa using hh)))⟩
  have ht0 : t.value 0 = some b := by simp [t]
  have hbad (p : Condition ℕ A) (hp : p ∈ Decides 0) :
      ¬ Compatible t (includeValues ι p) := by
    intro ⟨r, hrt, hrp⟩
    have hp' : p.value 0 ≠ none := hp
    cases hv : p.value 0 with
    | none => exact hp' hv
    | some a =>
      have ha : (includeValues ι p).value 0 = some (ι a) := by
        simp [includeValues, hv]
      exact hb a (Option.some.inj ((hrp 0 (ι a) ha).symm.trans (hrt 0 b ht0)))
  refine ⟨t, ht0, le_empty t, ?_, ?_, ?_, ?_⟩
  · intro D hD
    obtain ⟨p, hp, _⟩ := hΓ D hD empty
    exact ⟨p, hp, includeValues ι p, le_empty _, le_rfl⟩
  · intro h
    obtain ⟨p, hp, hc⟩ := h (Decides 0) hDecide
    exact hbad p hp hc
  · intro Δ H hH ht
    have impossible : ¬ ∃ G, Generic Γ G ∧ Set.MapsTo (includeValues ι) G H := by
      rintro ⟨G, hG, hMap⟩
      obtain ⟨p, hp, hpG⟩ := hG.2.2.2 (Decides 0) hDecide
      obtain ⟨r, _, hr₁, hr₂⟩ := hH.2.2.1 ht (hMap hpG)
      exact hbad p hp ⟨r, hr₁, hr₂⟩
    exact ⟨fun hG ↦ impossible ⟨_, hG, fun _ hp ↦ hp⟩, impossible⟩
  · exact fun E hE ↦ sequence_generic E hE t

private theorem repaired : RepairedClaim := by
  classical
  intro P Q _ _ hP j Γ Δ q H hjMono hjCompat hDirected hMaster hTransfer hH hq
  have hDense (D : Set P) (hD : D ∈ Γ) : Dense (TransferTest j q D) := by
    intro r
    by_cases hc : Compatible r q
    · obtain ⟨s, hsr, hsq⟩ := hc
      obtain ⟨p, hp, u, hus, hup⟩ := hMaster s hsq D hD
      exact ⟨u, Or.inr ⟨p, hp, hup⟩, hus.trans hsr⟩
    · exact ⟨r, Or.inl hc, le_rfl⟩
  have hMeet (D : Set P) (hD : D ∈ Γ) : (D ∩ j ⁻¹' H).Nonempty := by
    obtain ⟨r, hr, hrH⟩ := hH.2.2.2 (TransferTest j q D) (hTransfer D hD)
    obtain ⟨s, _, hsr, hsq⟩ := hH.2.2.1 hrH hq
    change (¬ Compatible r q ∨ ∃ p ∈ D, r ≤ j p) at hr
    rcases hr with hIncompat | ⟨p, hp, hrp⟩
    · exact (hIncompat ⟨s, hsr, hsq⟩).elim
    · exact ⟨p, hp, hH.2.1 hrH hrp⟩
  refine ⟨hDense, ?_, ?_, ?_, hMeet⟩
  · let p := Classical.choice hP
    obtain ⟨r, hr⟩ := hMeet (DirectednessTest p p) (hDirected p p)
    exact ⟨r, hr.2⟩
  · intro p q hp hpq
    exact hH.2.1 hp (hjMono hpq)
  · intro a b ha hb
    obtain ⟨p, hp, hpH⟩ := hMeet (DirectednessTest a b) (hDirected a b)
    obtain ⟨r, _, hrp, hra⟩ := hH.2.2.1 hpH ha
    obtain ⟨s, _, hsp, hsb⟩ := hH.2.2.1 hpH hb
    change (¬ Compatible p a ∨ ¬ Compatible p b ∨ (p ≤ a ∧ p ≤ b)) at hp
    rcases hp with hpa | hpb | ⟨hpa, hpb⟩
    · exact (hpa (hjCompat p a ⟨r, hrp, hra⟩)).elim
    · exact (hpb (hjCompat p b ⟨s, hsp, hsb⟩)).elim
    · exact ⟨p, hpH, hpa, hpb⟩

private theorem cohen : CohenClaim := by
  classical
  intro I J _ _ Γ Δ hΓ hDecides hTransfer
  constructor
  · intro q
    constructor
    · intro r _ D hD
      obtain ⟨p, hp, hpr⟩ := hΓ D hD r.1
      exact ⟨p, hp, (p, r.2), ⟨hpr, le_rfl⟩, ⟨le_rfl, le_empty _⟩⟩
    · intro hStrong
      obtain ⟨i, hi⟩ := q.1.finite.infinite_compl.nonempty
      obtain ⟨p, hp, hpq⟩ := hStrong (Decides i) (hDecides i)
      have hnot : p.value i ≠ none := hp
      have hnone : q.1.value i = none := by
        by_contra hn
        exact hi hn
      cases hv : p.value i with
      | none => exact hnot hv
      | some v =>
        have h : (none : Option Bool) = some v := hnone.symm.trans (hpq.1 i v hv)
        cases h
  · intro H hH
    have hproj (r : Condition I Bool × Condition J Bool) (hr : r ∈ H) :
        cohenMap (J := J) r.1 ∈ H :=
      hH.2.1 hr ⟨le_rfl, le_empty _⟩
    refine ⟨⟨?_, ?_, ?_, ?_⟩, fun _ hp ↦ hp⟩
    · obtain ⟨r, hr⟩ := hH.1
      exact ⟨r.1, hproj r hr⟩
    · intro p q hp hpq
      exact hH.2.1 hp ⟨hpq, le_rfl⟩
    · intro p q hp hq
      obtain ⟨r, hr, hrp, hrq⟩ := hH.2.2.1 hp hq
      exact ⟨r.1, hproj r hr, hrp.1, hrq.1⟩
    · intro D hD
      obtain ⟨r, hr, hrH⟩ := hH.2.2.2 (Prod.fst ⁻¹' D) (hTransfer D hD)
      exact ⟨r.1, hr, hproj r hrH⟩

private theorem lifting : LiftingClaim := by
  classical
  intro P Q NameM NameN Mext Next Formula M N j jName G H eqFormula negFormula
    genericM genericN hEqM hEqN hNegM hNegN hTruthM hTruthN hForces hMap hGeneric
  have hForward n (φ : Formula n) (v : Fin n → NameM)
      (hv : M.holds n φ (M.eval ∘ v)) : N.holds n φ (N.eval ∘ (jName ∘ v)) := by
    obtain ⟨p, hp, hφ⟩ := (hTruthM n φ v).mp hv
    exact (hTruthN n φ (jName ∘ v)).mpr ⟨j p, hMap hp, (hForces n φ v p).mp hφ⟩
  have hWell (s t : NameM) (h : M.eval s = M.eval t) :
      N.eval (jName s) = N.eval (jName t) := by
    let v : Fin 2 → NameM := ![s, t]
    have h0 : M.holds 2 eqFormula (M.eval ∘ v) := (hEqM _).mpr h
    exact (hEqN _).mp (hForward 2 eqFormula v h0)
  let names : Mext → NameM := fun x ↦ Classical.choose (M.onto x)
  have hNames (x : Mext) : M.eval (names x) = x := Classical.choose_spec (M.onto x)
  let k : Mext → Next := N.eval ∘ jName ∘ names
  have hk (s : NameM) : k (M.eval s) = N.eval (jName s) :=
    hWell (names (M.eval s)) s (hNames (M.eval s))
  refine ⟨k, hk, (hk genericM).trans (congrArg N.eval hGeneric), ?_⟩
  intro n φ v
  let nv : Fin n → NameM := names ∘ v
  have hM : M.eval ∘ nv = v := funext (fun i ↦ hNames (v i))
  have hN : N.eval ∘ (jName ∘ nv) = k ∘ v := rfl
  have forward (ψ : Formula n) (h : M.holds n ψ v) : N.holds n ψ (k ∘ v) := by
    rw [← hN]
    exact hForward n ψ nv (by rwa [hM])
  refine ⟨forward φ, fun h ↦ ?_⟩
  by_contra hn
  exact (hNegN n φ _).mp (forward (negFormula n φ) ((hNegM n φ _).mpr hn)) h

end OMA.P_mo_491631

theorem OMA.solution : type_of% @OMA.S_mo_491631.main :=
  ⟨OMA.P_mo_491631.collapse, OMA.P_mo_491631.repaired, OMA.P_mo_491631.cohen,
    OMA.P_mo_491631.lifting⟩
