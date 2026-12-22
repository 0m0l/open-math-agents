import OMAStatements.S_mo_281548

open OMA.S_mo_281548

/-!
# Proof for `mo-281548`: The Finite Axiomatizability of `KP` Revisited

First-principles proof of `OMA.S_mo_281548.main` in `KPModel` (without Infinity),
establishing Q2 (finite power sets), von Neumann rank existence, Q4 (finite rank
implies finite), Q3 (infinite set implies `ω` exists), the `KP`/`KPI` dichotomy,
Q1 (syntactic `Δ₁^KP`-definability of finiteness via `finForm` and `infForm`),
standard finite-ordinal embedding in every `KP` model, and concrete models
realizing both `KP + ¬Inf` (`HFModel` on `Nat`) and `KPI` (`HSetModel` via
hereditarily countable sets).
-/

/-! ## Section 1: Basic `KPModel` Constructors and `Δ₀` Satisfaction -/

private lemma exists_empty (M : KPModel) : ∃ e : M.Carrier, IsEmpty M e :=
  M.empty_ax

private lemma exists_sing (M : KPModel) (a : M.Carrier) : ∃ s : M.Carrier, IsSing M s a := by
  obtain ⟨s, hs⟩ := M.pair_ax a a
  exact ⟨s, fun z => by rw [hs]; exact ⟨fun h => h.elim id id, fun h => Or.inl h⟩⟩

private lemma exists_kpair (M : KPModel) (a b : M.Carrier) : ∃ p : M.Carrier, IsKPair M p a b := by
  obtain ⟨s, hs⟩ := exists_sing M a
  obtain ⟨q, hq⟩ := M.pair_ax a b
  obtain ⟨p, hp⟩ := M.pair_ax s q
  exact ⟨p, s, q, hs, hq, hp⟩

private lemma exists_union2 (M : KPModel) (a b : M.Carrier) :
    ∃ u : M.Carrier, ∀ z : M.Carrier, M.mem z u ↔ M.mem z a ∨ M.mem z b := by
  obtain ⟨p, hp⟩ := M.pair_ax a b
  obtain ⟨u, hu⟩ := M.union_ax p
  refine ⟨u, fun z => ?_⟩
  rw [hu]
  constructor
  · rintro ⟨y, hy, hzy⟩
    rcases (hp y).mp hy with rfl | rfl
    · exact Or.inl hzy
    · exact Or.inr hzy
  · rintro (h | h)
    · exact ⟨a, (hp a).mpr (Or.inl rfl), h⟩
    · exact ⟨b, (hp b).mpr (Or.inr rfl), h⟩

private lemma exists_insert (M : KPModel) (a b : M.Carrier) :
    ∃ u : M.Carrier, ∀ z : M.Carrier, M.mem z u ↔ M.mem z a ∨ z = b := by
  obtain ⟨s, hs⟩ := exists_sing M b
  obtain ⟨u, hu⟩ := exists_union2 M a s
  exact ⟨u, fun z => by rw [hu, hs]⟩

private lemma exists_succ (M : KPModel) (n : M.Carrier) : ∃ m : M.Carrier, IsSuccOf M m n :=
  exists_insert M n n

private lemma exists_diff_sing (M : KPModel) (a c : M.Carrier) :
    ∃ d : M.Carrier, ∀ z : M.Carrier, M.mem z d ↔ M.mem z a ∧ z ≠ c := by
  have hD : IsDelta0 (.imp (.eq 0 1) .bot) := ⟨trivial, trivial⟩
  obtain ⟨d, hd⟩ := M.delta0_sep (.imp (.eq 0 1) .bot) hD a (fun _ => c)
  exact ⟨d, fun z => hd z⟩

private lemma kpair_inj (M : KPModel) {p a₁ b₁ a₂ b₂ : M.Carrier}
    (h1 : IsKPair M p a₁ b₁) (h2 : IsKPair M p a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  rcases h1 with ⟨s₁, q₁, hs₁, hq₁, hp₁⟩
  rcases h2 with ⟨s₂, q₂, hs₂, hq₂, hp₂⟩
  have ha : a₁ = a₂ := by
    have hmem : M.mem s₁ p := (hp₁ s₁).mpr (Or.inl rfl)
    rcases (hp₂ s₁).mp hmem with h | h
    · have : M.mem a₁ s₂ := h ▸ (hs₁ a₁).mpr rfl
      exact (hs₂ a₁).mp this
    · have : M.mem a₂ s₁ := h ▸ (hq₂ a₂).mpr (Or.inl rfl)
      exact ((hs₁ a₂).mp this).symm
  subst ha
  have hs_eq : s₁ = s₂ := M.ext _ _ (fun z => by rw [hs₁, hs₂])
  subst hs_eq
  refine ⟨rfl, ?_⟩
  have hq_mem : M.mem q₁ p := (hp₁ q₁).mpr (Or.inr rfl)
  rcases (hp₂ q₁).mp hq_mem with hq1s | hq1q2
  · have hb1 : b₁ = a₁ := (hs₁ b₁).mp (hq1s ▸ (hq₁ b₁).mpr (Or.inr rfl))
    have hq2_mem : M.mem q₂ p := (hp₂ q₂).mpr (Or.inr rfl)
    rcases (hp₁ q₂).mp hq2_mem with hq2s | hq2q1
    · have hb2 : b₂ = a₁ := (hs₁ b₂).mp (hq2s ▸ (hq₂ b₂).mpr (Or.inr rfl))
      rw [hb1, hb2]
    · have hb2 : b₂ = a₁ := (hs₁ b₂).mp (hq1s ▸ hq2q1 ▸ (hq₂ b₂).mpr (Or.inr rfl))
      rw [hb1, hb2]
  · have hb1_in : b₁ = a₁ ∨ b₁ = b₂ := (hq₂ b₁).mp (hq1q2 ▸ (hq₁ b₁).mpr (Or.inr rfl))
    have hb2_in : b₂ = a₁ ∨ b₂ = b₁ := (hq₁ b₂).mp (hq1q2.symm ▸ (hq₂ b₂).mpr (Or.inr rfl))
    rcases hb1_in with h1a | h12
    · rcases hb2_in with h2a | h21
      · rw [h1a, h2a]
      · exact h21.symm
    · exact h12

private lemma kpair_eq (M : KPModel) {p₁ p₂ a b : M.Carrier}
    (h1 : IsKPair M p₁ a b) (h2 : IsKPair M p₂ a b) : p₁ = p₂ := by
  rcases h1 with ⟨s₁, q₁, hs₁, hq₁, hp₁⟩
  rcases h2 with ⟨s₂, q₂, hs₂, hq₂, hp₂⟩
  have hs : s₁ = s₂ := M.ext _ _ (fun z => by rw [hs₁, hs₂])
  have hq : q₁ = q₂ := M.ext _ _ (fun z => by rw [hq₁, hq₂])
  subst hs; subst hq
  exact M.ext _ _ (fun z => by rw [hp₁, hp₂])

private lemma sat_fEmpty (M : KPModel) (ρ : Nat → M.Carrier) (x : Nat) :
    SatSet M.mem ρ (fEmpty x) ↔ IsEmpty M (ρ x) := Iff.rfl

private lemma sat_fSing (M : KPModel) (ρ : Nat → M.Carrier) (s a : Nat) :
    SatSet M.mem ρ (fSing s a) ↔ IsSing M (ρ s) (ρ a) := by
  simp only [fSing, SatSet, extEnv, IsSing]
  constructor
  · rintro ⟨ha, hall⟩ z
    exact ⟨fun hz => hall z hz, fun hz => hz ▸ ha⟩
  · intro h
    exact ⟨(h (ρ a)).mpr rfl, fun z hz => (h z).mp hz⟩

private lemma sat_fPair (M : KPModel) (ρ : Nat → M.Carrier) (p a b : Nat) :
    SatSet M.mem ρ (fPair p a b) ↔ IsPair M (ρ p) (ρ a) (ρ b) := by
  simp only [fPair, SatSet, extEnv, IsPair]
  constructor
  · rintro ⟨ha, hb, hall⟩ z
    exact ⟨fun hz => hall z hz, fun h => h.elim (fun e => e ▸ ha) (fun e => e ▸ hb)⟩
  · intro h
    exact ⟨(h (ρ a)).mpr (Or.inl rfl), (h (ρ b)).mpr (Or.inr rfl), fun z hz => (h z).mp hz⟩

private lemma sat_fKPair (M : KPModel) (ρ : Nat → M.Carrier) (p a b : Nat) :
    SatSet M.mem ρ (fKPair p a b) ↔ IsKPair M (ρ p) (ρ a) (ρ b) := by
  simp only [fKPair, SatSet, sat_fSing, sat_fPair, extEnv, IsKPair]
  constructor
  · rintro ⟨s, _, q, _, hs, hq, hp⟩
    exact ⟨s, q, hs, hq, hp⟩
  · rintro ⟨s, q, hs, hq, hp⟩
    exact ⟨s, (hp s).mpr (Or.inl rfl), q, (hp q).mpr (Or.inr rfl), hs, hq, hp⟩

private lemma sat_fInj (M : KPModel) (ρ : Nat → M.Carrier) (f a b : Nat) :
    SatSet M.mem ρ (fInj f a b) ↔ IsInj M (ρ f) (ρ a) (ρ b) := by
  simp only [fInj, SatSet, sat_fKPair, extEnv, IsInj]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨x, hx, y, hy, hkp⟩ := h1 p hp
      exact ⟨x, y, hx, hy, hkp⟩
    · intro x hx
      obtain ⟨y, hy, p, hp, hkp⟩ := h2 x hx
      exact ⟨y, p, hy, hp, hkp⟩
    · intro x y₁ y₂ p₁ p₂ hx hy₁ hy₂ hp₁ hp₂ hkp₁ hkp₂
      exact h3 x hx y₁ hy₁ y₂ hy₂ ⟨⟨p₁, hp₁, hkp₁⟩, ⟨p₂, hp₂, hkp₂⟩⟩
    · intro x₁ x₂ y p₁ p₂ hx₁ hx₂ hy hp₁ hp₂ hkp₁ hkp₂
      exact h4 x₁ hx₁ x₂ hx₂ y hy ⟨⟨p₁, hp₁, hkp₁⟩, ⟨p₂, hp₂, hkp₂⟩⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨x, y, hx, hy, hkp⟩ := h1 p hp
      exact ⟨x, hx, y, hy, hkp⟩
    · intro x hx
      obtain ⟨y, p, hy, hp, hkp⟩ := h2 x hx
      exact ⟨y, hy, p, hp, hkp⟩
    · rintro x hx y₁ hy₁ y₂ hy₂ ⟨⟨p₁, hp₁, hkp₁⟩, ⟨p₂, hp₂, hkp₂⟩⟩
      exact h3 x y₁ y₂ p₁ p₂ hx hy₁ hy₂ hp₁ hp₂ hkp₁ hkp₂
    · rintro x₁ hx₁ x₂ hx₂ y hy ⟨⟨p₁, hp₁, hkp₁⟩, ⟨p₂, hp₂, hkp₂⟩⟩
      exact h4 x₁ x₂ y p₁ p₂ hx₁ hx₂ hy hp₁ hp₂ hkp₁ hkp₂

private lemma sat_fBij (M : KPModel) (ρ : Nat → M.Carrier) (f a b : Nat) :
    SatSet M.mem ρ (fBij f a b) ↔ IsBij M (ρ f) (ρ a) (ρ b) := by
  simp only [fBij, SatSet, sat_fInj, sat_fKPair, extEnv, IsBij]
  constructor
  · rintro ⟨hinj, hsurj⟩
    refine ⟨hinj, fun y hy => ?_⟩
    obtain ⟨x, hx, p, hp, hkp⟩ := hsurj y hy
    exact ⟨x, p, hx, hp, hkp⟩
  · rintro ⟨hinj, hsurj⟩
    refine ⟨hinj, fun y hy => ?_⟩
    obtain ⟨x, p, hx, hp, hkp⟩ := hsurj y hy
    exact ⟨x, hx, p, hp, hkp⟩

private lemma sat_fTrans (M : KPModel) (ρ : Nat → M.Carrier) (x : Nat) :
    SatSet M.mem ρ (fTrans x) ↔ IsTrans M (ρ x) := by
  simp only [fTrans, SatSet, extEnv, IsTrans]
  exact ⟨fun h y z hy hz => h y hy z hz, fun h y hy z hz => h y z hy hz⟩

private lemma sat_fOrd (M : KPModel) (ρ : Nat → M.Carrier) (x : Nat) :
    SatSet M.mem ρ (fOrd x) ↔ IsOrd M (ρ x) := by
  simp only [fOrd, SatSet, sat_fTrans, extEnv, IsOrd]

private lemma sat_fSuccOf (M : KPModel) (ρ : Nat → M.Carrier) (m n : Nat) :
    SatSet M.mem ρ (fSuccOf m n) ↔ IsSuccOf M (ρ m) (ρ n) := by
  simp only [fSuccOf, SatSet, extEnv, IsSuccOf]
  constructor
  · rintro ⟨hnm, hsub, hmem⟩ z
    exact ⟨fun hz => hmem z hz, fun h => h.elim (fun hz => hsub z hz) (fun e => e ▸ hnm)⟩
  · intro h
    exact ⟨(h (ρ n)).mpr (Or.inr rfl), fun z hz => (h z).mpr (Or.inl hz), fun z hz => (h z).mp hz⟩

private lemma sat_fSucc (M : KPModel) (ρ : Nat → M.Carrier) (y : Nat) :
    SatSet M.mem ρ (fSucc y) ↔ IsSucc M (ρ y) := by
  simp only [fSucc, SatSet, sat_fSuccOf, extEnv, IsSucc]

private lemma sat_fFinOrd (M : KPModel) (ρ : Nat → M.Carrier) (n : Nat) :
    SatSet M.mem ρ (fFinOrd n) ↔ IsFinOrd M (ρ n) := by
  simp only [fFinOrd, SatSet, sat_fOrd, sat_fEmpty, sat_fSucc, extEnv, IsFinOrd]

private lemma isDelta0_fEmpty (x : Nat) : IsDelta0 (fEmpty x) := trivial
private lemma isDelta0_fSing (s a : Nat) : IsDelta0 (fSing s a) := ⟨trivial, trivial⟩
private lemma isDelta0_fPair (p a b : Nat) : IsDelta0 (fPair p a b) := ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩
private lemma isDelta0_fKPair (p a b : Nat) : IsDelta0 (fKPair p a b) :=
  ⟨isDelta0_fSing _ _, ⟨isDelta0_fPair _ _ _, isDelta0_fPair _ _ _⟩⟩
private lemma isDelta0_fInj (f a b : Nat) : IsDelta0 (fInj f a b) :=
  ⟨isDelta0_fKPair _ _ _,
    ⟨isDelta0_fKPair _ _ _,
      ⟨⟨⟨isDelta0_fKPair _ _ _, isDelta0_fKPair _ _ _⟩, trivial⟩,
        ⟨⟨isDelta0_fKPair _ _ _, isDelta0_fKPair _ _ _⟩, trivial⟩⟩⟩⟩
private lemma isDelta0_fBij (f a b : Nat) : IsDelta0 (fBij f a b) :=
  ⟨isDelta0_fInj _ _ _, isDelta0_fKPair _ _ _⟩
private lemma isDelta0_fTrans (x : Nat) : IsDelta0 (fTrans x) := trivial
private lemma isDelta0_fOrd (x : Nat) : IsDelta0 (fOrd x) := ⟨isDelta0_fTrans x, isDelta0_fTrans 0⟩
private lemma isDelta0_fSuccOf (m n : Nat) : IsDelta0 (fSuccOf m n) := ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩
private lemma isDelta0_fSucc (y : Nat) : IsDelta0 (fSucc y) := isDelta0_fSuccOf _ _
private lemma isDelta0_fFinOrd (n : Nat) : IsDelta0 (fFinOrd n) :=
  ⟨isDelta0_fOrd _, ⟨⟨isDelta0_fEmpty _, isDelta0_fSucc _⟩, ⟨isDelta0_fEmpty _, isDelta0_fSucc _⟩⟩⟩
private lemma isDelta0_fOmega (w : Nat) : IsDelta0 (fOmega w) :=
  ⟨isDelta0_fEmpty 0, ⟨isDelta0_fFinOrd 0, isDelta0_fSuccOf 0 1⟩⟩

/-! ## Section 2: Ordinals, Finite Ordinals, and Standard Embedding in `KPModel` -/

private lemma mem_irrefl (M : KPModel) (x : M.Carrier) : ¬ M.mem x x := by
  induction x using M.wf.induction with
  | h x ih => exact fun hxx => ih x hxx hxx

private lemma ord_mem_isOrd (M : KPModel) {α β : M.Carrier} (hα : IsOrd M α) (hβα : M.mem β α) :
    IsOrd M β :=
  ⟨hα.2 β hβα, fun γ hγ => hα.2 γ (hα.1 β γ hβα hγ)⟩

private lemma ord_trichotomy (M : KPModel) {α β : M.Carrier} (hα : IsOrd M α) (hβ : IsOrd M β) :
    M.mem α β ∨ α = β ∨ M.mem β α := by
  revert β
  induction α using M.wf.induction with
  | h α ihα =>
    intro β hβ
    induction β using M.wf.induction with
    | h β ihβ =>
      by_cases h1 : ∃ x : M.Carrier, M.mem x α ∧ ¬ M.mem x β
      · rcases h1 with ⟨x, hxα, hxnβ⟩
        have hxOrd : IsOrd M x := ord_mem_isOrd M hα hxα
        rcases ihα x hxα hxOrd hβ with h | h | h
        · exact False.elim (hxnβ h)
        · exact Or.inr (Or.inr (h ▸ hxα))
        · exact Or.inr (Or.inr (hα.1 x β hxα h))
      · by_cases h2 : ∃ y : M.Carrier, M.mem y β ∧ ¬ M.mem y α
        · rcases h2 with ⟨y, hyβ, hynα⟩
          have hyOrd : IsOrd M y := ord_mem_isOrd M hβ hyβ
          rcases ihβ y hyβ hyOrd with h | h | h
          · exact Or.inl (hβ.1 y α hyβ h)
          · exact Or.inl (h ▸ hyβ)
          · exact False.elim (hynα h)
        · refine Or.inr (Or.inl (M.ext α β (fun z => ⟨fun hz => ?_, fun hz => ?_⟩)))
          · exact Classical.byContradiction (fun hnz => h1 ⟨z, hz, hnz⟩)
          · exact Classical.byContradiction (fun hnz => h2 ⟨z, hz, hnz⟩)

private lemma ord_succ (M : KPModel) {α β : M.Carrier} (hα : IsOrd M α) (hβ : IsSuccOf M β α) :
    IsOrd M β := by
  refine ⟨fun y z hy hz => ?_, fun y hy => ?_⟩
  · rcases (hβ y).mp hy with hyα | rfl
    · exact (hβ z).mpr (Or.inl (hα.1 y z hyα hz))
    · exact (hβ z).mpr (Or.inl hz)
  · rcases (hβ y).mp hy with hyα | rfl
    · exact hα.2 y hyα
    · exact hα.1

private lemma finOrd_empty (M : KPModel) {e : M.Carrier} (he : IsEmpty M e) : IsFinOrd M e :=
  ⟨⟨fun y _ hy => False.elim (he y hy), fun y hy => False.elim (he y hy)⟩,
    Or.inl he, fun m hm => False.elim (he m hm)⟩

private lemma finOrd_succ (M : KPModel) {n m : M.Carrier} (hn : IsFinOrd M n) (hm : IsSuccOf M m n) :
    IsFinOrd M m := by
  refine ⟨ord_succ M hn.1 hm, Or.inr ⟨n, (hm n).mpr (Or.inr rfl), hm⟩, fun k hk => ?_⟩
  rcases (hm k).mp hk with hkn | rfl
  · exact hn.2.2 k hkn
  · exact hn.2.1

private lemma finOrd_mem (M : KPModel) {n m : M.Carrier} (hn : IsFinOrd M n) (hmn : M.mem m n) :
    IsFinOrd M m :=
  ⟨ord_mem_isOrd M hn.1 hmn, hn.2.2 m hmn, fun k hk => hn.2.2 k (hn.1.1 m k hmn hk)⟩

private lemma sat_fOmega (M : KPModel) (ρ : Nat → M.Carrier) (w : Nat) :
    SatSet M.mem ρ (fOmega w) ↔ IsOmega M (ρ w) := by
  simp only [fOmega, SatSet, sat_fEmpty, sat_fFinOrd, sat_fSuccOf, extEnv, IsOmega]
  constructor
  · rintro ⟨⟨e, hew, he⟩, hall, hsucc⟩ z
    refine ⟨fun hzw => hall z hzw, fun hz => ?_⟩
    induction z using M.wf.induction with
    | h z ih =>
      rcases hz.2.1 with hze | ⟨k, hkz, hzk⟩
      · have : z = e := M.ext _ _ (fun u => ⟨fun h => False.elim (hze u h), fun h => False.elim (he u h)⟩)
        exact this ▸ hew
      · have hkw : M.mem k (ρ w) := ih k hkz (finOrd_mem M hz hkz)
        obtain ⟨m, hmw, hmk⟩ := hsucc k hkw
        have : z = m := M.ext _ _ (fun u => by rw [hzk, hmk])
        exact this ▸ hmw
  · intro h
    obtain ⟨e, he⟩ := exists_empty M
    refine ⟨⟨e, (h e).mpr (finOrd_empty M he), he⟩, fun z hz => (h z).mp hz, fun n hn => ?_⟩
    obtain ⟨m, hm⟩ := exists_succ M n
    exact ⟨m, (h m).mpr (finOrd_succ M ((h n).mp hn) hm), hm⟩

private noncomputable def natEmb (M : KPModel) : Nat → M.Carrier
  | 0 => Classical.choose (exists_empty M)
  | n + 1 => Classical.choose (exists_succ M (natEmb M n))

private lemma exists_nat_emb (M : KPModel) :
    ∃ emb : Nat → M.Carrier,
      (∀ i j : Nat, i ≠ j → emb i ≠ emb j) ∧ (∀ n : Nat, IsFinOrd M (emb n)) := by
  let emb := natEmb M
  have hemb_zero : IsEmpty M (emb 0) := Classical.choose_spec (exists_empty M)
  have hemb_succ : ∀ n, IsSuccOf M (emb (n + 1)) (emb n) := fun n =>
    Classical.choose_spec (exists_succ M (emb n))
  have hemb_fin : ∀ n, IsFinOrd M (emb n) := by
    intro n
    induction n with
    | zero => exact finOrd_empty M hemb_zero
    | succ n ih => exact finOrd_succ M ih (hemb_succ n)
  have hemb_lt : ∀ i j : Nat, i < j → M.mem (emb i) (emb j) := by
    intro i j hlt
    induction j with
    | zero => exact False.elim (Nat.not_lt_zero _ hlt)
    | succ j ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | rfl
      · exact (hemb_succ j (emb i)).mpr (Or.inl (ih h))
      · exact (hemb_succ i (emb i)).mpr (Or.inr rfl)
  refine ⟨emb, fun i j hne heq => ?_, hemb_fin⟩
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact mem_irrefl M (emb i) (heq ▸ hemb_lt i j h)
  · exact mem_irrefl M (emb j) (heq.symm ▸ hemb_lt j i h)

/-! ## Section 3: Finite Sets, Subsets, Power Sets (`Q2`), and Finite Pigeonhole -/

private lemma isFinite_empty (M : KPModel) {e : M.Carrier} (he : IsEmpty M e) : IsFinite M e := by
  refine ⟨e, e, finOrd_empty M he, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro p hp; exact False.elim (he p hp)
  · intro x hx; exact False.elim (he x hx)
  · intro x _ _ _ _ hx; exact False.elim (he x hx)
  · intro x _ _ _ _ hx; exact False.elim (he x hx)
  · intro y hy; exact False.elim (he y hy)

private lemma isFinite_insert (M : KPModel) {x a u : M.Carrier}
    (hx : IsFinite M x) (hu : ∀ z : M.Carrier, M.mem z u ↔ M.mem z x ∨ z = a) :
    IsFinite M u := by
  by_cases ha : M.mem a x
  · have : u = x := M.ext _ _ (fun z => ⟨fun hz => (hu z).mp hz |>.elim id (fun e => e ▸ ha),
      fun hz => (hu z).mpr (Or.inl hz)⟩)
    exact this ▸ hx
  · rcases hx with ⟨n, f, hn, ⟨h1, h2, h3, h4⟩, hsurj⟩
    obtain ⟨m, hm⟩ := exists_succ M n
    obtain ⟨p₀, hp₀⟩ := exists_kpair M n a
    obtain ⟨g, hg⟩ := exists_insert M f p₀
    refine ⟨m, g, finOrd_succ M hn hm, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro p hp
      rcases (hg p).mp hp with hpf | rfl
      · obtain ⟨i, y, hi, hy, hkp⟩ := h1 p hpf
        exact ⟨i, y, (hm i).mpr (Or.inl hi), (hu y).mpr (Or.inl hy), hkp⟩
      · exact ⟨n, a, (hm n).mpr (Or.inr rfl), (hu a).mpr (Or.inr rfl), hp₀⟩
    · intro i hi
      rcases (hm i).mp hi with hin | rfl
      · obtain ⟨y, p, hy, hp, hkp⟩ := h2 i hin
        exact ⟨y, p, (hu y).mpr (Or.inl hy), (hg p).mpr (Or.inl hp), hkp⟩
      · exact ⟨a, p₀, (hu a).mpr (Or.inr rfl), (hg p₀).mpr (Or.inr rfl), hp₀⟩
    · intro i y₁ y₂ p₁ p₂ hi hy₁ hy₂ hp₁ hp₂ hkp₁ hkp₂
      rcases (hg p₁).mp hp₁ with hp₁f | rfl <;> rcases (hg p₂).mp hp₂ with hp₂f | rfl
      · obtain ⟨i', y₁', hi', hy₁', hkp₁'⟩ := h1 p₁ hp₁f
        obtain ⟨i'', y₂', _, hy₂', hkp₂'⟩ := h1 p₂ hp₂f
        have ⟨e1, e2⟩ := kpair_inj M hkp₁ hkp₁'
        have ⟨_, e4⟩ := kpair_inj M hkp₂ hkp₂'
        exact h3 i y₁ y₂ p₁ p₂ (e1 ▸ hi') (e2 ▸ hy₁') (e4 ▸ hy₂') hp₁f hp₂f hkp₁ hkp₂
      · obtain ⟨i', _, hi', _, hkp₁'⟩ := h1 p₁ hp₁f
        have ⟨e1, _⟩ := kpair_inj M hkp₁ hkp₁'
        have ⟨e2, _⟩ := kpair_inj M hkp₂ hp₀
        rw [← e1, e2] at hi'; exact False.elim (mem_irrefl M n hi')
      · obtain ⟨i', _, hi', _, hkp₂'⟩ := h1 p₂ hp₂f
        have ⟨e1, _⟩ := kpair_inj M hkp₂ hkp₂'
        have ⟨e2, _⟩ := kpair_inj M hkp₁ hp₀
        rw [← e1, e2] at hi'; exact False.elim (mem_irrefl M n hi')
      · exact (kpair_inj M hkp₁ hkp₂).2
    · intro i₁ i₂ y p₁ p₂ hi₁ hi₂ hy hp₁ hp₂ hkp₁ hkp₂
      rcases (hg p₁).mp hp₁ with hp₁f | rfl <;> rcases (hg p₂).mp hp₂ with hp₂f | rfl
      · obtain ⟨i₁', y', hi₁', hy', hkp₁'⟩ := h1 p₁ hp₁f
        obtain ⟨i₂', _, hi₂', _, hkp₂'⟩ := h1 p₂ hp₂f
        have ⟨e1, e2⟩ := kpair_inj M hkp₁ hkp₁'
        have ⟨e3, _⟩ := kpair_inj M hkp₂ hkp₂'
        exact h4 i₁ i₂ y p₁ p₂ (e1 ▸ hi₁') (e3 ▸ hi₂') (e2 ▸ hy') hp₁f hp₂f hkp₁ hkp₂
      · obtain ⟨_, y', _, hy', hkp₁'⟩ := h1 p₁ hp₁f
        have ⟨_, e2⟩ := kpair_inj M hkp₁ hkp₁'
        have ⟨_, e4⟩ := kpair_inj M hkp₂ hp₀
        exact False.elim (ha (e4 ▸ e2 ▸ hy'))
      · obtain ⟨_, y', _, hy', hkp₂'⟩ := h1 p₂ hp₂f
        have ⟨_, e2⟩ := kpair_inj M hkp₂ hkp₂'
        have ⟨_, e4⟩ := kpair_inj M hkp₁ hp₀
        exact False.elim (ha (e4 ▸ e2 ▸ hy'))
      · exact (kpair_inj M hkp₁ hkp₂).1
    · intro y hy
      rcases (hu y).mp hy with hyx | rfl
      · obtain ⟨i, p, hi, hp, hkp⟩ := hsurj y hyx
        exact ⟨i, p, (hm i).mpr (Or.inl hi), (hg p).mpr (Or.inl hp), hkp⟩
      · exact ⟨n, p₀, (hm n).mpr (Or.inr rfl), (hg p₀).mpr (Or.inr rfl), hp₀⟩

private lemma bij_restrict_succ (M : KPModel) {n m x f : M.Carrier}
    (_hn : IsFinOrd M n) (hm : IsSuccOf M n m) (hf : IsBij M f n x) :
    ∃ a x' f' : M.Carrier,
      M.mem a x ∧ (∀ z : M.Carrier, M.mem z x' ↔ M.mem z x ∧ z ≠ a) ∧
      IsBij M f' m x' := by
  rcases hf with ⟨⟨h1, h2, h3, h4⟩, hsurj⟩
  have hmn : M.mem m n := (hm m).mpr (Or.inr rfl)
  obtain ⟨a, p₀, hax, hp₀f, hkp₀⟩ := h2 m hmn
  obtain ⟨x', hx'⟩ := exists_diff_sing M x a
  obtain ⟨f', hf'⟩ := exists_diff_sing M f p₀
  refine ⟨a, x', f', hax, hx', ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro p hp
    rcases (hf' p).mp hp with ⟨hpf, hpne⟩
    obtain ⟨i, y, hin, hyx, hkp⟩ := h1 p hpf
    have him : M.mem i m := by
      rcases (hm i).mp hin with h | rfl
      · exact h
      · have hy : y = a := h3 i y a p p₀ hmn hyx hax hpf hp₀f hkp hkp₀
        exact False.elim (hpne (kpair_eq M hkp (hy ▸ hkp₀)))
    have hyne : y ≠ a := by
      intro rfl
      have hi : i = m := h4 i m y p p₀ hin hmn hax hpf hp₀f hkp hkp₀
      exact mem_irrefl M m (hi ▸ him)
    exact ⟨i, y, him, (hx' y).mpr ⟨hyx, hyne⟩, hkp⟩
  · intro i him
    have hin : M.mem i n := (hm i).mpr (Or.inl him)
    obtain ⟨y, p, hyx, hpf, hkp⟩ := h2 i hin
    have hyne : y ≠ a := by
      intro rfl
      have hi : i = m := h4 i m y p p₀ hin hmn hax hpf hp₀f hkp hkp₀
      exact mem_irrefl M m (hi ▸ him)
    have hpne : p ≠ p₀ := by
      intro rfl
      have ⟨hi, _⟩ := kpair_inj M hkp hkp₀
      exact mem_irrefl M m (hi ▸ him)
    exact ⟨y, p, (hx' y).mpr ⟨hyx, hyne⟩, (hf' p).mpr ⟨hpf, hpne⟩, hkp⟩
  · intro i y₁ y₂ p₁ p₂ him hy₁ hy₂ hp₁ hp₂ hkp₁ hkp₂
    exact h3 i y₁ y₂ p₁ p₂ ((hm i).mpr (Or.inl him)) ((hx' y₁).mp hy₁).1 ((hx' y₂).mp hy₂).1
      ((hf' p₁).mp hp₁).1 ((hf' p₂).mp hp₂).1 hkp₁ hkp₂
  · intro i₁ i₂ y p₁ p₂ hi₁ hi₂ hy hp₁ hp₂ hkp₁ hkp₂
    exact h4 i₁ i₂ y p₁ p₂ ((hm i₁).mpr (Or.inl hi₁)) ((hm i₂).mpr (Or.inl hi₂))
      ((hx' y).mp hy).1 ((hf' p₁).mp hp₁).1 ((hf' p₂).mp hp₂).1 hkp₁ hkp₂
  · intro y hy
    rcases (hx' y).mp hy with ⟨hyx, hyne⟩
    obtain ⟨i, p, hin, hpf, hkp⟩ := hsurj y hyx
    have him : M.mem i m := by
      rcases (hm i).mp hin with h | rfl
      · exact h
      · exact False.elim (hyne (h3 i y a p p₀ hmn hyx hax hpf hp₀f hkp hkp₀))
    have hpne : p ≠ p₀ := by
      intro rfl
      exact hyne (kpair_inj M hkp hkp₀).2
    exact ⟨i, p, him, (hf' p).mpr ⟨hpf, hpne⟩, hkp⟩

private lemma isFinite_sub (M : KPModel) {x s : M.Carrier}
    (hx : IsFinite M x) (hsub : IsSub M s x) : IsFinite M s := by
  rcases hx with ⟨n, f, hn, hf⟩
  refine (fun (aux : ∀ n : M.Carrier, IsFinOrd M n → ∀ x f : M.Carrier, IsBij M f n x →
      ∀ s : M.Carrier, IsSub M s x → IsFinite M s) => aux n hn x f hf s hsub) ?_
  intro n
  induction n using M.wf.induction with
  | h n ih =>
    intro hn x f hf s hsub
    rcases hn.2.1 with hne | ⟨m, hmn, hm⟩
    · have hse : IsEmpty M s := fun z hz => by
        obtain ⟨i, _, hi, _, _⟩ := hf.2 z (hsub z hz)
        exact hne i hi
      exact isFinite_empty M hse
    · obtain ⟨a, x', f', _, hx', hf'⟩ := bij_restrict_succ M hn hm hf
      obtain ⟨s', hs'⟩ := exists_diff_sing M s a
      have hs'sub : IsSub M s' x' := fun z hz => by
        rcases (hs' z).mp hz with ⟨hzs, hzne⟩
        exact (hx' z).mpr ⟨hsub z hzs, hzne⟩
      have hfin_s' : IsFinite M s' := ih m hmn (finOrd_mem M hn hmn) x' f' hf' s' hs'sub
      by_cases has : M.mem a s
      · exact isFinite_insert M hfin_s' (fun z => by
          rw [hs']
          constructor
          · intro hzs
            by_cases hza : z = a
            · exact Or.inr hza
            · exact Or.inl ⟨hzs, hza⟩
          · rintro (⟨hzs, _⟩ | rfl)
            · exact hzs
            · exact has)
      · have hseq : s = s' := M.ext _ _ (fun z => ⟨fun hzs => (hs' z).mpr ⟨hzs, fun e => has (e ▸ hzs)⟩,
          fun hzs' => ((hs' z).mp hzs').1⟩)
        exact hseq ▸ hfin_s'

private lemma isFinite_union (M : KPModel) {x y u : M.Carrier}
    (hx : IsFinite M x) (hy : IsFinite M y)
    (hu : ∀ z : M.Carrier, M.mem z u ↔ M.mem z x ∨ M.mem z y) : IsFinite M u := by
  rcases hy with ⟨n, f, hn, hf⟩
  refine (fun (aux : ∀ n : M.Carrier, IsFinOrd M n → ∀ y f : M.Carrier, IsBij M f n y →
      ∀ u : M.Carrier, (∀ z : M.Carrier, M.mem z u ↔ M.mem z x ∨ M.mem z y) → IsFinite M u) =>
      aux n hn y f hf u hu) ?_
  intro n
  induction n using M.wf.induction with
  | h n ih =>
    intro hn y f hf u hu
    rcases hn.2.1 with hne | ⟨m, hmn, hm⟩
    · have hye : IsEmpty M y := fun z hz => by
        obtain ⟨i, _, hi, _, _⟩ := hf.2 z hz
        exact hne i hi
      have : u = x := M.ext _ _ (fun z => ⟨fun h => (hu z).mp h |>.elim id (fun hyz => False.elim (hye z hyz)),
        fun h => (hu z).mpr (Or.inl h)⟩)
      exact this ▸ hx
    · obtain ⟨a, y', f', hay, hy', hf'⟩ := bij_restrict_succ M hn hm hf
      obtain ⟨u', hu'⟩ := exists_union2 M x y'
      have hfin_u' : IsFinite M u' := ih m hmn (finOrd_mem M hn hmn) y' f' hf' u' hu'
      refine isFinite_insert M (a := a) hfin_u' (fun z => ?_)
      rw [hu, hu']
      constructor
      · rintro (hzx | hzy)
        · exact Or.inl (Or.inl hzx)
        · by_cases hza : z = a
          · exact Or.inr hza
          · exact Or.inl (Or.inr ((hy' z).mpr ⟨hzy, hza⟩))
      · rintro ((hzx | hzy') | rfl)
        · exact Or.inl hzx
        · exact Or.inr ((hy' z).mp hzy').1
        · exact Or.inr hay

/-- `Δ₀` formula expressing `v_z = v_y ∪ {v_a}`. -/
private def fInsertEq (z y a : Nat) : SetForm :=
  .and (.mem a z)
    (.and (.ball y (.mem 0 (z + 1)))
      (.ball z (.or (.mem 0 (y + 1)) (.eq 0 (a + 1)))))

private lemma isDelta0_fInsertEq (z y a : Nat) : IsDelta0 (fInsertEq z y a) :=
  ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩

private lemma sat_fInsertEq (M : KPModel) (ρ : Nat → M.Carrier) (z y a : Nat) :
    SatSet M.mem ρ (fInsertEq z y a) ↔ ∀ w : M.Carrier, M.mem w (ρ z) ↔ M.mem w (ρ y) ∨ w = ρ a := by
  simp only [fInsertEq, SatSet, extEnv]
  constructor
  · rintro ⟨ha, hsub, hall⟩ w
    exact ⟨fun hw => hall w hw, fun h => h.elim (fun hw => hsub w hw) (fun e => e ▸ ha)⟩
  · intro h
    exact ⟨(h (ρ a)).mpr (Or.inr rfl), fun w hw => (h w).mpr (Or.inl hw), fun w hw => (h w).mp hw⟩

private lemma exists_insert_image (M : KPModel) (p a : M.Carrier) :
    ∃ q : M.Carrier, ∀ z : M.Carrier, M.mem z q ↔ ∃ y : M.Carrier, M.mem y p ∧
      ∀ w : M.Carrier, M.mem w z ↔ M.mem w y ∨ w = a := by
  have hcoll : ∀ y : M.Carrier, M.mem y p →
      ∃ z : M.Carrier, SatSet M.mem (extEnv (extEnv (fun _ => a) y) z) (fInsertEq 0 1 2) := by
    intro y _
    obtain ⟨z, hz⟩ := exists_insert M y a
    exact ⟨z, (sat_fInsertEq M _ 0 1 2).mpr hz⟩
  obtain ⟨B, hB⟩ := M.delta0_coll (fInsertEq 0 1 2) (isDelta0_fInsertEq 0 1 2) p (fun _ => a) hcoll
  let φ : SetForm := .bex 1 (fInsertEq 1 0 3)
  have hD : IsDelta0 φ := isDelta0_fInsertEq 1 0 3
  obtain ⟨q, hq⟩ := M.delta0_sep φ hD B (extEnv (fun _ => a) p)
  refine ⟨q, fun z => ?_⟩
  rw [hq]
  simp only [φ, SatSet, sat_fInsertEq, extEnv]
  constructor
  · rintro ⟨_, y, hyp, hzy⟩
    exact ⟨y, hyp, hzy⟩
  · rintro ⟨y, hyp, hzy⟩
    obtain ⟨z', hz'B, hz'y⟩ := hB y hyp
    have hzz' : z = z' := M.ext _ _ (fun w => by
      rw [hzy w]
      exact ((sat_fInsertEq M _ 0 1 2).mp hz'y w).symm)
    exact ⟨hzz' ▸ hz'B, y, hyp, hzy⟩

private lemma isFinite_insert_image (M : KPModel) {p a q : M.Carrier}
    (hp : IsFinite M p)
    (hq : ∀ z : M.Carrier, M.mem z q ↔ ∃ y : M.Carrier, M.mem y p ∧
      ∀ w : M.Carrier, M.mem w z ↔ M.mem w y ∨ w = a) :
    IsFinite M q := by
  rcases hp with ⟨n, f, hn, hf⟩
  refine (fun (aux : ∀ n : M.Carrier, IsFinOrd M n → ∀ p f : M.Carrier, IsBij M f n p →
      ∀ q : M.Carrier, (∀ z : M.Carrier, M.mem z q ↔ ∃ y : M.Carrier, M.mem y p ∧
        ∀ w : M.Carrier, M.mem w z ↔ M.mem w y ∨ w = a) → IsFinite M q) =>
      aux n hn p f hf q hq) ?_
  intro n
  induction n using M.wf.induction with
  | h n ih =>
    intro hn p f hf q hq
    rcases hn.2.1 with hne | ⟨m, hmn, hm⟩
    · have hqe : IsEmpty M q := fun z hz => by
        obtain ⟨y, hyp, _⟩ := (hq z).mp hz
        obtain ⟨i, _, hi, _, _⟩ := hf.2 y hyp
        exact hne i hi
      exact isFinite_empty M hqe
    · obtain ⟨y₀, p', f', hy₀p, hp', hf'⟩ := bij_restrict_succ M hn hm hf
      obtain ⟨q', hq'⟩ := exists_insert_image M p' a
      have hfin_q' : IsFinite M q' := ih m hmn (finOrd_mem M hn hmn) p' f' hf' q' hq'
      obtain ⟨z₀, hz₀⟩ := exists_insert M y₀ a
      refine isFinite_insert M (a := z₀) hfin_q' (fun z => ?_)
      rw [hq, hq']
      constructor
      · rintro ⟨y, hyp, hzy⟩
        by_cases hy : y = y₀
        · subst hy
          exact Or.inr (M.ext _ _ (fun w => by rw [hzy, hz₀]))
        · exact Or.inl ⟨y, (hp' y).mpr ⟨hyp, hy⟩, hzy⟩
      · rintro (⟨y, hyp', hzy⟩ | rfl)
        · exact ⟨y, ((hp' y).mp hyp').1, hzy⟩
        · exact ⟨y₀, hy₀p, hz₀⟩

/-- **Q2 (`mo-281548`)**: For every finite set `x` in any `KPModel`, `𝒫(x)` exists and is finite. -/
private lemma finite_powerSet (M : KPModel) (x : M.Carrier) (hx : IsFinite M x) :
    ∃ p : M.Carrier, IsPowerSet M x p ∧ IsFinite M p := by
  rcases hx with ⟨n, f, hn, hf⟩
  refine (fun (aux : ∀ n : M.Carrier, IsFinOrd M n → ∀ x f : M.Carrier, IsBij M f n x →
      ∃ p : M.Carrier, IsPowerSet M x p ∧ IsFinite M p) => aux n hn x f hf) ?_
  intro n
  induction n using M.wf.induction with
  | h n ih =>
    intro hn x f hf
    rcases hn.2.1 with hne | ⟨m, hmn, hm⟩
    · have hxe : IsEmpty M x := fun z hz => by
        obtain ⟨i, _, hi, _, _⟩ := hf.2 z hz
        exact hne i hi
      obtain ⟨p, hp⟩ := exists_sing M x
      have hpow : IsPowerSet M x p := fun y => by
        rw [hp]
        refine ⟨fun h => h ▸ fun _ hz => hz, fun hsub => M.ext _ _ (fun z =>
          ⟨fun hz => hsub z hz, fun hz => False.elim (hxe z hz)⟩)⟩
      obtain ⟨e, he⟩ := exists_empty M
      have hfin_p : IsFinite M p := isFinite_insert M (isFinite_empty M he) (fun z => by
        rw [hp]; exact ⟨fun h => Or.inr h, fun h => h.elim (fun h0 => False.elim (he z h0)) id⟩)
      exact ⟨p, hpow, hfin_p⟩
    · obtain ⟨a, x', f', hax, hx', hf'⟩ := bij_restrict_succ M hn hm hf
      obtain ⟨p', hp', hfin_p'⟩ := ih m hmn (finOrd_mem M hn hmn) x' f' hf'
      obtain ⟨q, hq⟩ := exists_insert_image M p' a
      have hfin_q : IsFinite M q := isFinite_insert_image M hfin_p' hq
      obtain ⟨p, hp⟩ := exists_union2 M p' q
      refine ⟨p, fun y => ?_, isFinite_union M hfin_p' hfin_q hp⟩
      rw [hp, hp', hq]
      constructor
      · rintro (hyx' | ⟨y', hy'p', hyy'⟩)
        · exact fun z hz => ((hx' z).mp (hyx' z hz)).1
        · intro z hz
          rcases (hyy' z).mp hz with hzy' | rfl
          · exact ((hx' z).mp ((hp' y').mp hy'p' z hzy')).1
          · exact hax
      · intro hsub
        by_cases hay : M.mem a y
        · obtain ⟨y', hy'⟩ := exists_diff_sing M y a
          have hy'sub : IsSub M y' x' := fun z hz => by
            rcases (hy' z).mp hz with ⟨hzy, hzne⟩
            exact (hx' z).mpr ⟨hsub z hzy, hzne⟩
          refine Or.inr ⟨y', (hp' y').mpr hy'sub, fun w => ?_⟩
          rw [hy']
          constructor
          · intro hwy
            by_cases hwa : w = a
            · exact Or.inr hwa
            · exact Or.inl ⟨hwy, hwa⟩
          · rintro (⟨hwy, _⟩ | rfl)
            · exact hwy
            · exact hay
        · exact Or.inl (fun z hz => (hx' z).mpr ⟨hsub z hz, fun e => hay (e ▸ hz)⟩)

private lemma no_inj_succ_of_bij (M : KPModel) :
    ∀ k : M.Carrier, IsFinOrd M k →
      ∀ x g : M.Carrier, IsBij M g k x →
        ∀ m : M.Carrier, IsSuccOf M m k → ¬ ∃ f : M.Carrier, IsInj M f m x := by
  intro k
  induction k using M.wf.induction with
  | h k ih =>
    intro hk x g hg m hm ⟨f, h1, h2, h3, h4⟩
    rcases hk.2.1 with hke | ⟨j, hjk, hj⟩
    · have hxe : IsEmpty M x := fun z hz => by
        obtain ⟨i, _, hi, _, _⟩ := hg.2 z hz
        exact hke i hi
      obtain ⟨y, _, hyx, _, _⟩ := h2 k ((hm k).mpr (Or.inr rfl))
      exact hxe y hyx
    · obtain ⟨a, x', g', hax, hx', hg'⟩ := bij_restrict_succ M hk hj hg
      have hkm : M.mem k m := (hm k).mpr (Or.inr rfl)
      obtain ⟨b, p_k, hbx, hpkf, hkpk⟩ := h2 k hkm
      obtain ⟨f₀, hf₀⟩ := exists_diff_sing M f p_k
      have hf₀_sub : ∀ p, M.mem p f₀ → ∃ i y, M.mem i k ∧ M.mem y x ∧ IsKPair M p i y := by
        intro p hp
        rcases (hf₀ p).mp hp with ⟨hpf, hpne⟩
        obtain ⟨i, y, him, hyx, hkp⟩ := h1 p hpf
        have hik : M.mem i k := by
          rcases (hm i).mp him with h | rfl
          · exact h
          · have hyb : y = b := h3 i y b p p_k hkm hyx hbx hpf hpkf hkp hkpk
            exact False.elim (hpne (kpair_eq M hkp (hyb ▸ hkpk)))
        exact ⟨i, y, hik, hyx, hkp⟩
      by_cases hba : b = a
      · -- `f(k) = a`, so `f₀` injects `k` into `x'`
        subst hba
        refine ih j hjk (finOrd_mem M hk hjk) x' g' hg' k hj ⟨f₀, ?_, ?_, ?_, ?_⟩
        · intro p hp
          obtain ⟨i, y, hik, hyx, hkp⟩ := hf₀_sub p hp
          have hyne : y ≠ b := by
            intro rfl
            have hi : i = k := h4 i k y p p_k ((hm i).mpr (Or.inl hik)) hkm hbx
              ((hf₀ p).mp hp).1 hpkf hkp hkpk
            exact mem_irrefl M k (hi ▸ hik)
          exact ⟨i, y, hik, (hx' y).mpr ⟨hyx, hyne⟩, hkp⟩
        · intro i hik
          obtain ⟨y, p, hyx, hpf, hkp⟩ := h2 i ((hm i).mpr (Or.inl hik))
          have hpne : p ≠ p_k := fun e => mem_irrefl M k ((kpair_inj M (e ▸ hkp) hkpk).1 ▸ hik)
          have hyne : y ≠ b := fun e => mem_irrefl M k
            ((h4 i k b p p_k ((hm i).mpr (Or.inl hik)) hkm hbx hpf hpkf (e ▸ hkp) hkpk) ▸ hik)
          exact ⟨y, p, (hx' y).mpr ⟨hyx, hyne⟩, (hf₀ p).mpr ⟨hpf, hpne⟩, hkp⟩
        · intro i y₁ y₂ p₁ p₂ hik hy₁ hy₂ hp₁ hp₂ hkp₁ hkp₂
          exact h3 i y₁ y₂ p₁ p₂ ((hm i).mpr (Or.inl hik)) ((hx' y₁).mp hy₁).1 ((hx' y₂).mp hy₂).1
            ((hf₀ p₁).mp hp₁).1 ((hf₀ p₂).mp hp₂).1 hkp₁ hkp₂
        · intro i₁ i₂ y p₁ p₂ hi₁ hi₂ hy hp₁ hp₂ hkp₁ hkp₂
          exact h4 i₁ i₂ y p₁ p₂ ((hm i₁).mpr (Or.inl hi₁)) ((hm i₂).mpr (Or.inl hi₂))
            ((hx' y).mp hy).1 ((hf₀ p₁).mp hp₁).1 ((hf₀ p₂).mp hp₂).1 hkp₁ hkp₂
      · -- `b ∈ x'`
        have hbx' : M.mem b x' := (hx' b).mpr ⟨hbx, hba⟩
        by_cases hhit : ∃ i₀ p₀ : M.Carrier, M.mem i₀ k ∧ M.mem p₀ f₀ ∧ IsKPair M p₀ i₀ a
        · rcases hhit with ⟨i₀, p₀, hi₀k, hp₀f₀, hkp₀⟩
          obtain ⟨f₁, hf₁⟩ := exists_diff_sing M f₀ p₀
          obtain ⟨p_new, hkp_new⟩ := exists_kpair M i₀ b
          obtain ⟨f₂, hf₂⟩ := exists_insert M f₁ p_new
          have hno_b_f₀ : ∀ p i, M.mem p f₀ → IsKPair M p i b → False := by
            intro p i hp hkp
            obtain ⟨i', y', hi'k, _, hkp'⟩ := hf₀_sub p hp
            have ⟨e1, e2⟩ := kpair_inj M hkp hkp'
            have hik : M.mem i k := e1 ▸ hi'k
            have hi : i = k := h4 i k b p p_k ((hm i).mpr (Or.inl hik)) hkm hbx
              ((hf₀ p).mp hp).1 hpkf hkp hkpk
            exact mem_irrefl M k (hi ▸ hik)
          refine ih j hjk (finOrd_mem M hk hjk) x' g' hg' k hj ⟨f₂, ?_, ?_, ?_, ?_⟩
          · intro p hp
            rcases (hf₂ p).mp hp with hp1 | rfl
            · rcases (hf₁ p).mp hp1 with ⟨hp0, hpne0⟩
              obtain ⟨i, y, hik, hyx, hkp⟩ := hf₀_sub p hp0
              have hyne : y ≠ a := by
                intro rfl
                have hi : i = i₀ := h4 i i₀ y p p₀ ((hm i).mpr (Or.inl hik))
                  ((hm i₀).mpr (Or.inl hi₀k)) hax ((hf₀ p).mp hp0).1 ((hf₀ p₀).mp hp₀f₀).1 hkp hkp₀
                exact hpne0 (kpair_eq M hkp (hi ▸ hkp₀))
              exact ⟨i, y, hik, (hx' y).mpr ⟨hyx, hyne⟩, hkp⟩
            · exact ⟨i₀, b, hi₀k, hbx', hkp_new⟩
          · intro i hik
            by_cases hi : i = i₀
            · subst hi
              exact ⟨b, p_new, hbx', (hf₂ p_new).mpr (Or.inr rfl), hkp_new⟩
            · obtain ⟨y, p, hyx, hpf, hkp⟩ := h2 i ((hm i).mpr (Or.inl hik))
              have hpne_k : p ≠ p_k := fun e => mem_irrefl M k ((kpair_inj M (e ▸ hkp) hkpk).1 ▸ hik)
              have hpf₀ : M.mem p f₀ := (hf₀ p).mpr ⟨hpf, hpne_k⟩
              have hpne_0 : p ≠ p₀ := fun e => hi (kpair_inj M (e ▸ hkp) hkp₀).1
              have hyne : y ≠ a := fun e => hi
                (h4 i i₀ a p p₀ ((hm i).mpr (Or.inl hik)) ((hm i₀).mpr (Or.inl hi₀k))
                  hax hpf ((hf₀ p₀).mp hp₀f₀).1 (e ▸ hkp) hkp₀)
              exact ⟨y, p, (hx' y).mpr ⟨hyx, hyne⟩, (hf₂ p).mpr (Or.inl ((hf₁ p).mpr ⟨hpf₀, hpne_0⟩)), hkp⟩
          · intro i y₁ y₂ p₁ p₂ hik hy₁ hy₂ hp₁ hp₂ hkp₁ hkp₂
            rcases (hf₂ p₁).mp hp₁ with hp1 | rfl <;> rcases (hf₂ p₂).mp hp₂ with hp2 | rfl
            · exact h3 i y₁ y₂ p₁ p₂ ((hm i).mpr (Or.inl hik)) ((hx' y₁).mp hy₁).1
                ((hx' y₂).mp hy₂).1 ((hf₀ p₁).mp ((hf₁ p₁).mp hp1).1).1
                ((hf₀ p₂).mp ((hf₁ p₂).mp hp2).1).1 hkp₁ hkp₂
            · have ⟨e1, _⟩ := kpair_inj M hkp₂ hkp_new
              subst e1
              have hy1a : y₁ = a := h3 i y₁ a p₁ p₀ ((hm i).mpr (Or.inl hi₀k))
                ((hx' y₁).mp hy₁).1 hax ((hf₀ p₁).mp ((hf₁ p₁).mp hp1).1).1
                ((hf₀ p₀).mp hp₀f₀).1 hkp₁ hkp₀
              exact False.elim (((hx' y₁).mp hy₁).2 hy1a)
            · have ⟨e1, _⟩ := kpair_inj M hkp₁ hkp_new
              subst e1
              have hy2a : y₂ = a := h3 i y₂ a p₂ p₀ ((hm i).mpr (Or.inl hi₀k))
                ((hx' y₂).mp hy₂).1 hax ((hf₀ p₂).mp ((hf₁ p₂).mp hp2).1).1
                ((hf₀ p₀).mp hp₀f₀).1 hkp₂ hkp₀
              exact False.elim (((hx' y₂).mp hy₂).2 hy2a)
            · exact (kpair_inj M hkp₁ hkp₂).2
          · intro i₁ i₂ y p₁ p₂ hi₁ hi₂ hy hp₁ hp₂ hkp₁ hkp₂
            rcases (hf₂ p₁).mp hp₁ with hp1 | rfl <;> rcases (hf₂ p₂).mp hp₂ with hp2 | rfl
            · exact h4 i₁ i₂ y p₁ p₂ ((hm i₁).mpr (Or.inl hi₁)) ((hm i₂).mpr (Or.inl hi₂))
                ((hx' y).mp hy).1 ((hf₀ p₁).mp ((hf₁ p₁).mp hp1).1).1
                ((hf₀ p₂).mp ((hf₁ p₂).mp hp2).1).1 hkp₁ hkp₂
            · have ⟨_, e2⟩ := kpair_inj M hkp₂ hkp_new
              exact False.elim (hno_b_f₀ p₁ i₁ ((hf₁ p₁).mp hp1).1 (e2 ▸ hkp₁))
            · have ⟨_, e2⟩ := kpair_inj M hkp₁ hkp_new
              exact False.elim (hno_b_f₀ p₂ i₂ ((hf₁ p₂).mp hp2).1 (e2 ▸ hkp₂))
            · exact (kpair_inj M hkp₁ hkp₂).1
        · -- Nobody in `k` maps to `a`, so `f₀` directly injects `k` into `x'`
          refine ih j hjk (finOrd_mem M hk hjk) x' g' hg' k hj ⟨f₀, ?_, ?_, ?_, ?_⟩
          · intro p hp
            obtain ⟨i, y, hik, hyx, hkp⟩ := hf₀_sub p hp
            have hyne : y ≠ a := fun e => hhit ⟨i, p, hik, hp, e ▸ hkp⟩
            exact ⟨i, y, hik, (hx' y).mpr ⟨hyx, hyne⟩, hkp⟩
          · intro i hik
            obtain ⟨y, p, hyx, hpf, hkp⟩ := h2 i ((hm i).mpr (Or.inl hik))
            have hpne : p ≠ p_k := fun e => mem_irrefl M k ((kpair_inj M (e ▸ hkp) hkpk).1 ▸ hik)
            have hpf₀ : M.mem p f₀ := (hf₀ p).mpr ⟨hpf, hpne⟩
            have hyne : y ≠ a := fun e => hhit ⟨i, p, hik, hpf₀, e ▸ hkp⟩
            exact ⟨y, p, (hx' y).mpr ⟨hyx, hyne⟩, hpf₀, hkp⟩
          · intro i y₁ y₂ p₁ p₂ hik hy₁ hy₂ hp₁ hp₂ hkp₁ hkp₂
            exact h3 i y₁ y₂ p₁ p₂ ((hm i).mpr (Or.inl hik)) ((hx' y₁).mp hy₁).1
              ((hx' y₂).mp hy₂).1 ((hf₀ p₁).mp hp₁).1 ((hf₀ p₂).mp hp₂).1 hkp₁ hkp₂
          · intro i₁ i₂ y p₁ p₂ hi₁ hi₂ hy hp₁ hp₂ hkp₁ hkp₂
            exact h4 i₁ i₂ y p₁ p₂ ((hm i₁).mpr (Or.inl hi₁)) ((hm i₂).mpr (Or.inl hi₂))
              ((hx' y).mp hy).1 ((hf₀ p₁).mp hp₁).1 ((hf₀ p₂).mp hp₂).1 hkp₁ hkp₂

/-! ## Section 4: Rank Function Existence, `Q4`, `Q3`, Dichotomy, and `Q1` -/

/-- `Δ₀` formula expressing `IsRankFunc M (ρ h) (ρ t)`. -/
private def fRankFunc (h t : Nat) : SetForm :=
  .and (fTrans t)
    (.and
      (.ball h (.bex (t + 1) (.bex 1 (.bex 0 (.and (fOrd 0) (fKPair 3 2 0))))))
      (.and
        (.ball t (.bex (h + 1) (.bex 0 (.bex 0 (.and (fOrd 0) (fKPair 2 3 0))))))
        (.and
          (.ball h (.ball (h + 1) (.ball 1 (.ball 0 (.ball 3 (.ball 0 (.ball 4 (.ball 0
            (.imp (.and (fKPair 7 4 2) (fKPair 6 4 0)) (.eq 2 0))))))))))
          (.ball h (.ball 0 (.ball 0 (.ball 2 (.ball 0
            (.imp (fKPair 4 2 0)
              (.and
                (.ball 0 (.bex 3 (.bex (h + 7) (.bex 0 (.bex 0
                  (.and (fKPair 2 3 0) (.or (.mem 4 0) (.eq 4 0))))))))
                (.ball 2 (.ball (h + 6) (.ball 0 (.ball 0
                  (.imp (fKPair 2 3 0) (.and (.mem 0 4) (.ball 0 (.mem 0 5))))))))))))))))))

private lemma isDelta0_fRankFunc (h t : Nat) : IsDelta0 (fRankFunc h t) :=
  ⟨isDelta0_fTrans _,
    ⟨⟨isDelta0_fOrd _, isDelta0_fKPair _ _ _⟩,
      ⟨⟨isDelta0_fOrd _, isDelta0_fKPair _ _ _⟩,
        ⟨⟨⟨isDelta0_fKPair _ _ _, isDelta0_fKPair _ _ _⟩, trivial⟩,
          ⟨isDelta0_fKPair _ _ _,
            ⟨⟨isDelta0_fKPair _ _ _, ⟨trivial, trivial⟩⟩,
              ⟨isDelta0_fKPair _ _ _, ⟨trivial, trivial⟩⟩⟩⟩⟩⟩⟩⟩

private lemma kpair_snd_mem (M : KPModel) {p a b : M.Carrier} (h : IsKPair M p a b) :
    ∃ q : M.Carrier, M.mem q p ∧ M.mem b q := by
  rcases h with ⟨_, q, _, hq, hp⟩
  exact ⟨q, (hp q).mpr (Or.inr rfl), (hq b).mpr (Or.inr rfl)⟩

private lemma kpair_fst_mem (M : KPModel) {p a b : M.Carrier} (h : IsKPair M p a b) :
    ∃ s : M.Carrier, M.mem s p ∧ M.mem a s := by
  rcases h with ⟨s, _, hs, _, hp⟩
  exact ⟨s, (hp s).mpr (Or.inl rfl), (hs a).mpr rfl⟩

private lemma sat_fRankFunc (M : KPModel) (ρ : Nat → M.Carrier) (h t : Nat) :
    SatSet M.mem ρ (fRankFunc h t) ↔ IsRankFunc M (ρ h) (ρ t) := by
  simp only [fRankFunc, SatSet, sat_fTrans, sat_fOrd, sat_fKPair, extEnv, IsRankFunc]
  constructor
  · rintro ⟨htr, h1, h2, h3, h4⟩
    refine ⟨htr, ?_, ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨z, hzt, _, _, β, _, hβ, hkp⟩ := h1 p hp
      exact ⟨z, β, hzt, hβ, hkp⟩
    · intro z hzt
      obtain ⟨p, hph, _, _, β, _, hβ, hkp⟩ := h2 z hzt
      exact ⟨β, p, hβ, hph, hkp⟩
    · intro z β₁ β₂ p₁ p₂ hp₁ hp₂ hkp₁ hkp₂
      obtain ⟨s, hsp₁, hzs⟩ := kpair_fst_mem M hkp₁
      obtain ⟨q₁, hq₁p₁, hβ₁q₁⟩ := kpair_snd_mem M hkp₁
      obtain ⟨q₂, hq₂p₂, hβ₂q₂⟩ := kpair_snd_mem M hkp₂
      exact h3 p₁ hp₁ p₂ hp₂ s hsp₁ z hzs q₁ hq₁p₁ β₁ hβ₁q₁ q₂ hq₂p₂ β₂ hβ₂q₂ ⟨hkp₁, hkp₂⟩
    · intro z β p hph hkp δ
      obtain ⟨s, hsp, hzs⟩ := kpair_fst_mem M hkp
      obtain ⟨q, hqp, hβq⟩ := kpair_snd_mem M hkp
      obtain ⟨hl, hr⟩ := h4 p hph s hsp z hzs q hqp β hβq hkp
      constructor
      · intro hδ
        obtain ⟨w, hwz, p', hp'h, _, _, γ, _, hkp', hδγ⟩ := hl δ hδ
        exact ⟨w, γ, p', hwz, hp'h, hkp', hδγ⟩
      · rintro ⟨w, γ, p', hwz, hp'h, hkp', hδγ⟩
        obtain ⟨r', hr'p', hγr'⟩ := kpair_snd_mem M hkp'
        obtain ⟨hγβ, hsub⟩ := hr w hwz p' hp'h r' hr'p' γ hγr' hkp'
        rcases hδγ with h | rfl
        · exact hsub δ h
        · exact hγβ
  · rintro ⟨htr, h1, h2, h3, h4⟩
    refine ⟨htr, ?_, ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨z, β, hzt, hβ, hkp⟩ := h1 p hp
      obtain ⟨q, hqp, hβq⟩ := kpair_snd_mem M hkp
      exact ⟨z, hzt, q, hqp, β, hβq, hβ, hkp⟩
    · intro z hzt
      obtain ⟨β, p, hβ, hph, hkp⟩ := h2 z hzt
      obtain ⟨q, hqp, hβq⟩ := kpair_snd_mem M hkp
      exact ⟨p, hph, q, hqp, β, hβq, hβ, hkp⟩
    · intro p₁ hp₁ p₂ hp₂ _ _ z _ _ _ β₁ _ _ _ β₂ _ ⟨hkp₁, hkp₂⟩
      exact h3 z β₁ β₂ p₁ p₂ hp₁ hp₂ hkp₁ hkp₂
    · intro p hph _ _ z _ _ _ β _ hkp
      refine ⟨fun δ hδ => ?_, fun w hwz p' hp'h _ _ γ _ hkp' => ?_⟩
      · obtain ⟨w, γ, p', hwz, hp'h, hkp', hδγ⟩ := (h4 z β p hph hkp δ).mp hδ
        obtain ⟨r', hr'p', hγr'⟩ := kpair_snd_mem M hkp'
        exact ⟨w, hwz, p', hp'h, r', hr'p', γ, hγr', hkp', hδγ⟩
      · refine ⟨(h4 z β p hph hkp γ).mpr ⟨w, γ, p', hwz, hp'h, hkp', Or.inr rfl⟩,
          fun δ hδ => (h4 z β p hph hkp δ).mpr ⟨w, γ, p', hwz, hp'h, hkp', Or.inl hδ⟩⟩

private lemma rankFunc_unique (M : KPModel) {h₁ t₁ h₂ t₂ : M.Carrier}
    (hr₁ : IsRankFunc M h₁ t₁) (hr₂ : IsRankFunc M h₂ t₂) :
    ∀ z : M.Carrier, M.mem z t₁ → M.mem z t₂ →
      ∀ β₁ β₂ p₁ p₂ : M.Carrier, M.mem p₁ h₁ → M.mem p₂ h₂ →
        IsKPair M p₁ z β₁ → IsKPair M p₂ z β₂ → β₁ = β₂ := by
  intro z
  induction z using M.wf.induction with
  | h z ih =>
    intro hzt₁ hzt₂ β₁ β₂ p₁ p₂ hp₁ hp₂ hkp₁ hkp₂
    apply M.ext
    intro δ
    rw [hr₁.2.2.2.2 z β₁ p₁ hp₁ hkp₁ δ, hr₂.2.2.2.2 z β₂ p₂ hp₂ hkp₂ δ]
    constructor
    · rintro ⟨w, γ₁, q₁, hwz, hq₁, hkq₁, hδγ⟩
      have hwt₁ : M.mem w t₁ := hr₁.1 z w hzt₁ hwz
      have hwt₂ : M.mem w t₂ := hr₂.1 z w hzt₂ hwz
      obtain ⟨γ₂, q₂, _, hq₂, hkq₂⟩ := hr₂.2.2.1 w hwt₂
      have heq : γ₁ = γ₂ := ih w hwz hwt₁ hwt₂ γ₁ γ₂ q₁ q₂ hq₁ hq₂ hkq₁ hkq₂
      exact ⟨w, γ₂, q₂, hwz, hq₂, hkq₂, heq ▸ hδγ⟩
    · rintro ⟨w, γ₂, q₂, hwz, hq₂, hkq₂, hδγ⟩
      have hwt₁ : M.mem w t₁ := hr₁.1 z w hzt₁ hwz
      have hwt₂ : M.mem w t₂ := hr₂.1 z w hzt₂ hwz
      obtain ⟨γ₁, q₁, _, hq₁, hkq₁⟩ := hr₁.2.2.1 w hwt₁
      have heq : γ₁ = γ₂ := ih w hwz hwt₁ hwt₂ γ₁ γ₂ q₁ q₂ hq₁ hq₂ hkq₁ hkq₂
      exact ⟨w, γ₁, q₁, hwz, hq₁, hkq₁, heq.symm ▸ hδγ⟩

private lemma exists_rank (M : KPModel) (x : M.Carrier) : ∃ α : M.Carrier, IsRank M x α := by
  have aux : ∀ x : M.Carrier, ∃ t h : M.Carrier, M.mem x t ∧ IsRankFunc M h t := by
    intro x
    induction x using M.wf.induction with
    | h x ih =>
      -- Collect `(t_y, h_y)` for each `y ∈ x` via `Δ₀`-Collection on Kuratowski pairs `p = (t_y, h_y)`
      let φPair : SetForm :=
        .bex 0 (.bex 0 (.bex 2 (.bex 0
          (.and (fKPair 4 2 0) (.and (.mem 5 2) (fRankFunc 0 2))))))
      have hD_pair : IsDelta0 φPair := ⟨isDelta0_fKPair _ _ _, ⟨trivial, isDelta0_fRankFunc _ _⟩⟩
      have hcoll_y : ∀ y : M.Carrier, M.mem y x →
          ∃ p : M.Carrier, SatSet M.mem (extEnv (extEnv (fun _ => x) y) p) φPair := by
        intro y hyx
        obtain ⟨t, h, hyt, hr⟩ := ih y hyx
        obtain ⟨p, hkp⟩ := exists_kpair M t h
        obtain ⟨s, hsp, hts⟩ := kpair_fst_mem M hkp
        obtain ⟨q, hqp, hhq⟩ := kpair_snd_mem M hkp
        refine ⟨p, s, hsp, t, hts, q, hqp, h, hhq, ?_, hyt, ?_⟩
        · exact (sat_fKPair M _ 4 2 0).mpr hkp
        · exact (sat_fRankFunc M _ 0 2).mpr hr
      obtain ⟨P, hP⟩ := M.delta0_coll φPair hD_pair x (fun _ => x) hcoll_y
      obtain ⟨U₁, hU₁⟩ := M.union_ax P
      obtain ⟨B, hB⟩ := M.union_ax U₁
      -- Every `y ∈ x` has `t, h ∈ B` with `y ∈ t ∧ IsRankFunc M h t`
      have hB_cov : ∀ y : M.Carrier, M.mem y x →
          ∃ t h : M.Carrier, M.mem t B ∧ M.mem h B ∧ M.mem y t ∧ IsRankFunc M h t := by
        intro y hyx
        obtain ⟨p, hpP, s, hsp, t, hts, q, hqp, h, hhq, hkp, hyt, hr⟩ := hP y hyx
        have htB : M.mem t B := (hB t).mpr ⟨s, (hU₁ s).mpr ⟨p, hpP, hsp⟩, hts⟩
        have hhB : M.mem h B := (hB h).mpr ⟨q, (hU₁ q).mpr ⟨p, hpP, hqp⟩, hhq⟩
        exact ⟨t, h, htB, hhB, hyt, (sat_fRankFunc M _ 0 2).mp hr⟩
      -- Separate valid transitive sets `Tset = {t ∈ B : ∃ h ∈ B, IsRankFunc h t}`
      let φT : SetForm := .bex 1 (fRankFunc 0 1)
      obtain ⟨Tset, hTset⟩ := M.delta0_sep φT (isDelta0_fRankFunc 0 1) B (fun _ => B)
      obtain ⟨t', ht'⟩ := M.union_ax Tset
      -- Separate valid rank functions `Hset = {h ∈ B : ∃ t ∈ B, IsRankFunc h t}`
      let φH : SetForm := .bex 1 (fRankFunc 1 0)
      obtain ⟨Hset, hHset⟩ := M.delta0_sep φH (isDelta0_fRankFunc 1 0) B (fun _ => B)
      obtain ⟨h', hh'⟩ := M.union_ax Hset
      -- `h'` is a rank function on `t'` and `x ⊆ t'`
      have hx_sub_t' : IsSub M x t' := fun y hyx => by
        obtain ⟨t, h, htB, hhB, hyt, hr⟩ := hB_cov y hyx
        exact (ht' y).mpr ⟨t, (hTset t).mpr ⟨htB, h, hhB, (sat_fRankFunc M _ 0 1).mpr hr⟩, hyt⟩
      have hr' : IsRankFunc M h' t' := by
        have ht'_trans : IsTrans M t' := fun y z hy hz => by
          obtain ⟨t, htT, hyt⟩ := (ht' y).mp hy
          obtain ⟨_, h, _, hr⟩ := (hTset t).mp htT
          have hr_sem := (sat_fRankFunc M _ 0 1).mp hr
          exact (ht' z).mpr ⟨t, htT, hr_sem.1 y z hyt hz⟩
        refine ⟨ht'_trans, ?_, ?_, ?_, ?_⟩
        · intro p hp
          obtain ⟨h, hhH, hph⟩ := (hh' p).mp hp
          obtain ⟨hhB, t, htB, hr⟩ := (hHset h).mp hhH
          have hr_sem := (sat_fRankFunc M _ 1 0).mp hr
          obtain ⟨z, β, hzt, hβ, hkp⟩ := hr_sem.2.1 p hph
          have htT : M.mem t Tset := (hTset t).mpr ⟨htB, h, hhB, (sat_fRankFunc M _ 0 1).mpr hr_sem⟩
          exact ⟨z, β, (ht' z).mpr ⟨t, htT, hzt⟩, hβ, hkp⟩
        · intro z hzt'
          obtain ⟨t, htT, hzt⟩ := (ht' z).mp hzt'
          obtain ⟨htB, h, hhB, hr⟩ := (hTset t).mp htT
          have hr_sem := (sat_fRankFunc M _ 0 1).mp hr
          obtain ⟨β, p, hβ, hph, hkp⟩ := hr_sem.2.2.1 z hzt
          have hhH : M.mem h Hset := (hHset h).mpr ⟨hhB, t, htB, (sat_fRankFunc M _ 1 0).mpr hr_sem⟩
          exact ⟨β, p, hβ, (hh' p).mpr ⟨h, hhH, hph⟩, hkp⟩
        · intro z β₁ β₂ p₁ p₂ hp₁ hp₂ hkp₁ hkp₂
          obtain ⟨h₁, hh₁H, hp₁h₁⟩ := (hh' p₁).mp hp₁
          obtain ⟨_, t₁, _, hr₁⟩ := (hHset h₁).mp hh₁H
          have hr₁_sem := (sat_fRankFunc M _ 1 0).mp hr₁
          obtain ⟨z₁, _, hz₁t₁, _, hkp₁'⟩ := hr₁_sem.2.1 p₁ hp₁h₁
          have ez₁ : z = z₁ := (kpair_inj M hkp₁ hkp₁').1
          obtain ⟨h₂, hh₂H, hp₂h₂⟩ := (hh' p₂).mp hp₂
          obtain ⟨_, t₂, _, hr₂⟩ := (hHset h₂).mp hh₂H
          have hr₂_sem := (sat_fRankFunc M _ 1 0).mp hr₂
          obtain ⟨z₂, _, hz₂t₂, _, hkp₂'⟩ := hr₂_sem.2.1 p₂ hp₂h₂
          have ez₂ : z = z₂ := (kpair_inj M hkp₂ hkp₂').1
          exact rankFunc_unique M hr₁_sem hr₂_sem z (ez₁ ▸ hz₁t₁) (ez₂ ▸ hz₂t₂)
            β₁ β₂ p₁ p₂ hp₁h₁ hp₂h₂ hkp₁ hkp₂
        · intro z β p hph' hkp δ
          obtain ⟨h₁, hh₁H, hph₁⟩ := (hh' p).mp hph'
          obtain ⟨_, t₁, _, hr₁⟩ := (hHset h₁).mp hh₁H
          have hr₁_sem := (sat_fRankFunc M _ 1 0).mp hr₁
          rw [hr₁_sem.2.2.2.2 z β p hph₁ hkp δ]
          constructor
          · rintro ⟨w, γ, q, hwz, hqh₁, hkq, hδγ⟩
            exact ⟨w, γ, q, hwz, (hh' q).mpr ⟨h₁, hh₁H, hqh₁⟩, hkq, hδγ⟩
          · rintro ⟨w, γ, q, hwz, hqh', hkq, hδγ⟩
            obtain ⟨z₁, _, hz₁t₁, _, hkp₁'⟩ := hr₁_sem.2.1 p hph₁
            have hwt₁ : M.mem w t₁ := hr₁_sem.1 z w ((kpair_inj M hkp hkp₁').1 ▸ hz₁t₁) hwz
            obtain ⟨γ₁, q₁, _, hq₁h₁, hkq₁⟩ := hr₁_sem.2.2.1 w hwt₁
            obtain ⟨h₂, hh₂H, hqh₂⟩ := (hh' q).mp hqh'
            obtain ⟨_, t₂, _, hr₂⟩ := (hHset h₂).mp hh₂H
            have hr₂_sem := (sat_fRankFunc M _ 1 0).mp hr₂
            obtain ⟨w₂, _, hw₂t₂, _, hkq₂'⟩ := hr₂_sem.2.1 q hqh₂
            have hγeq : γ = γ₁ := rankFunc_unique M hr₂_sem hr₁_sem w
              ((kpair_inj M hkq hkq₂').1 ▸ hw₂t₂) hwt₁ γ γ₁ q q₁ hqh₂ hq₁h₁ hkq hkq₁
            exact ⟨w, γ₁, q₁, hwz, hq₁h₁, hkq₁, hγeq ▸ hδγ⟩
      -- If `x ∈ t'`, we are already done; otherwise extend `t'` by `x` and `h'` by `(x, α)`
      by_cases hxt' : M.mem x t'
      · exact ⟨t', h', hxt', hr'⟩
      · -- Collect `γ ∪ {γ}` for each `y ∈ x` with `(y, γ) ∈ h'`
        let φStep : SetForm :=
          .bex 2 (.bex 0 (.bex 0 (.and (fKPair 2 4 0) (fSuccOf 3 0))))
        have hD_step : IsDelta0 φStep := ⟨isDelta0_fKPair _ _ _, isDelta0_fSuccOf _ _⟩
        have hcoll_a : ∀ y : M.Carrier, M.mem y x →
            ∃ s : M.Carrier, SatSet M.mem (extEnv (extEnv (fun _ => h') y) s) φStep := by
          intro y hyx
          obtain ⟨γ, q, _, hqh', hkq⟩ := hr'.2.2.1 y (hx_sub_t' y hyx)
          obtain ⟨s, hs⟩ := exists_succ M γ
          obtain ⟨r, hrq, hγr⟩ := kpair_snd_mem M hkq
          refine ⟨s, q, hqh', r, hrq, γ, hγr, ?_, ?_⟩
          · exact (sat_fKPair M _ 2 4 0).mpr hkq
          · exact (sat_fSuccOf M _ 3 0).mpr hs
        obtain ⟨S_raw, hS_raw⟩ := M.delta0_coll φStep hD_step x (fun _ => h') hcoll_a
        let φSel : SetForm :=
          .bex 1 (.bex 3 (.bex 0 (.bex 0 (.and (fKPair 2 3 0) (fSuccOf 4 0)))))
        have hD_sel : IsDelta0 φSel := ⟨isDelta0_fKPair _ _ _, isDelta0_fSuccOf _ _⟩
        obtain ⟨S, hS⟩ := M.delta0_sep φSel hD_sel S_raw (extEnv (fun _ => h') x)
        obtain ⟨α, hα_def⟩ := M.union_ax S
        have hα_iff : ∀ δ : M.Carrier, M.mem δ α ↔
            ∃ w γ q : M.Carrier, M.mem w x ∧ M.mem q h' ∧ IsKPair M q w γ ∧ (M.mem δ γ ∨ δ = γ) := by
          intro δ
          rw [hα_def]
          constructor
          · rintro ⟨s, hsS, hδs⟩
            obtain ⟨_, w, hwx, q, hqh', _, _, γ, _, hkq, hsucc⟩ := (hS s).mp hsS
            exact ⟨w, γ, q, hwx, hqh', (sat_fKPair M _ 2 3 0).mp hkq,
              ((sat_fSuccOf M _ 4 0).mp hsucc δ).mp hδs⟩
          · rintro ⟨w, γ, q, hwx, hqh', hkq, hδγ⟩
            obtain ⟨s, hsraw, q', hq'h', _, _, γ', _, hkq', hsucc'⟩ := hS_raw w hwx
            have hγeq : γ = γ' := hr'.2.2.2.1 w γ γ' q q' hqh' hq'h' hkq
              ((sat_fKPair M _ 2 4 0).mp hkq')
            have hsS : M.mem s S := (hS s).mpr ⟨hsraw, w, hwx, q', hq'h',
              (kpair_snd_mem M ((sat_fKPair M _ 2 4 0).mp hkq')).choose,
              (kpair_snd_mem M ((sat_fKPair M _ 2 4 0).mp hkq')).choose_spec.1,
              γ', (kpair_snd_mem M ((sat_fKPair M _ 2 4 0).mp hkq')).choose_spec.2,
              (sat_fKPair M _ 2 3 0).mpr ((sat_fKPair M _ 2 4 0).mp hkq'),
              (sat_fSuccOf M _ 4 0).mpr ((sat_fSuccOf M _ 3 0).mp hsucc')⟩
            exact ⟨s, hsS, ((sat_fSuccOf M _ 3 0).mp hsucc' δ).mpr (hγeq ▸ hδγ)⟩
        have hα_ord : IsOrd M α := by
          refine ⟨fun δ η hδα hηδ => ?_, fun δ hδα => ?_⟩
          · obtain ⟨w, γ, q, hwx, hqh', hkq, hδγ⟩ := (hα_iff δ).mp hδα
            obtain ⟨_, γ', _, hγ'ord, hkq'⟩ := hr'.2.1 q hqh'
            have hγord : IsOrd M γ := (kpair_inj M hkq hkq').2 ▸ hγ'ord
            have hηγ : M.mem η γ := by
              rcases hδγ with h | rfl
              · exact hγord.1 δ η h hηδ
              · exact hηδ
            exact (hα_iff η).mpr ⟨w, γ, q, hwx, hqh', hkq, Or.inl hηγ⟩
          · obtain ⟨w, γ, q, hwx, hqh', hkq, hδγ⟩ := (hα_iff δ).mp hδα
            obtain ⟨_, γ', _, hγ'ord, hkq'⟩ := hr'.2.1 q hqh'
            have hγord : IsOrd M γ := (kpair_inj M hkq hkq').2 ▸ hγ'ord
            rcases hδγ with h | rfl
            · exact hγord.2 δ h
            · exact hγord.1
        obtain ⟨t, ht⟩ := exists_insert M t' x
        obtain ⟨p_x, hkpx⟩ := exists_kpair M x α
        obtain ⟨h, hh⟩ := exists_insert M h' p_x
        refine ⟨t, h, (ht x).mpr (Or.inr rfl), ?_, ?_, ?_, ?_, ?_⟩
        · intro y z hy hz
          rcases (ht y).mp hy with hyt' | rfl
          · exact (ht z).mpr (Or.inl (hr'.1 y z hyt' hz))
          · exact (ht z).mpr (Or.inl (hx_sub_t' z hz))
        · intro p hp
          rcases (hh p).mp hp with hph' | rfl
          · obtain ⟨z, β, hzt', hβ, hkp⟩ := hr'.2.1 p hph'
            exact ⟨z, β, (ht z).mpr (Or.inl hzt'), hβ, hkp⟩
          · exact ⟨x, α, (ht x).mpr (Or.inr rfl), hα_ord, hkpx⟩
        · intro z hzt
          rcases (ht z).mp hzt with hzt' | rfl
          · obtain ⟨β, p, hβ, hph', hkp⟩ := hr'.2.2.1 z hzt'
            exact ⟨β, p, hβ, (hh p).mpr (Or.inl hph'), hkp⟩
          · exact ⟨α, p_x, hα_ord, (hh p_x).mpr (Or.inr rfl), hkpx⟩
        · intro z β₁ β₂ p₁ p₂ hp₁ hp₂ hkp₁ hkp₂
          rcases (hh p₁).mp hp₁ with hp1 | rfl <;> rcases (hh p₂).mp hp₂ with hp2 | rfl
          · exact hr'.2.2.2.1 z β₁ β₂ p₁ p₂ hp1 hp2 hkp₁ hkp₂
          · obtain ⟨z₁, _, hz₁t', _, hkp1'⟩ := hr'.2.1 p₁ hp1
            have e1 : z = z₁ := (kpair_inj M hkp₁ hkp1').1
            have e2 : z = x := (kpair_inj M hkp₂ hkpx).1
            exact False.elim (hxt' (e2 ▸ e1 ▸ hz₁t'))
          · obtain ⟨z₂, _, hz₂t', _, hkp2'⟩ := hr'.2.1 p₂ hp2
            have e1 : z = z₂ := (kpair_inj M hkp₂ hkp2').1
            have e2 : z = x := (kpair_inj M hkp₁ hkpx).1
            exact False.elim (hxt' (e2 ▸ e1 ▸ hz₂t'))
          · exact (kpair_inj M hkp₁ hkp₂).2
        · intro z β p hph hkp δ
          rcases (hh p).mp hph with hph' | rfl
          · rw [hr'.2.2.2.2 z β p hph' hkp δ]
            constructor
            · rintro ⟨w, γ, q, hwz, hqh', hkq, hδγ⟩
              exact ⟨w, γ, q, hwz, (hh q).mpr (Or.inl hqh'), hkq, hδγ⟩
            · rintro ⟨w, γ, q, hwz, hqh, hkq, hδγ⟩
              rcases (hh q).mp hqh with hqh' | rfl
              · exact ⟨w, γ, q, hwz, hqh', hkq, hδγ⟩
              · obtain ⟨z₁, _, hz₁t', _, hkp1'⟩ := hr'.2.1 p hph'
                have e1 : z = z₁ := (kpair_inj M hkp hkp1').1
                have e2 : w = x := (kpair_inj M hkq hkpx).1
                exact False.elim (hxt' (e2 ▸ hr'.1 z w (e1 ▸ hz₁t') hwz))
          · have ⟨ez, eβ⟩ := kpair_inj M hkp hkpx
            subst ez; subst eβ
            rw [hα_iff δ]
            constructor
            · rintro ⟨w, γ, q, hwx, hqh', hkq, hδγ⟩
              exact ⟨w, γ, q, hwx, (hh q).mpr (Or.inl hqh'), hkq, hδγ⟩
            · rintro ⟨w, γ, q, hwx, hqh, hkq, hδγ⟩
              rcases (hh q).mp hqh with hqh' | rfl
              · exact ⟨w, γ, q, hwx, hqh', hkq, hδγ⟩
              · have e1 := (kpair_inj M hkq hkpx).1
                subst e1
                exact False.elim (mem_irrefl M w hwx)
  obtain ⟨t, h, hxt, hr⟩ := aux x
  obtain ⟨α, p, _, hph, hkp⟩ := hr.2.2.1 x hxt
  exact ⟨α, t, h, p, hxt, hr, hph, hkp⟩

/-- **Q4 (`mo-281548`)**: Every set of finite rank in any `KPModel` is finite. -/
private lemma finite_of_finOrd_rank (M : KPModel) (x α : M.Carrier)
    (hrank : IsRank M x α) (hα : IsFinOrd M α) : IsFinite M x := by
  rcases hrank with ⟨t, h, p_x, hxt, hr, hpxh, hkpx⟩
  let φLvl : SetForm := .bex 1 (.bex 3 (fKPair 0 2 1))
  have hD_lvl : IsDelta0 φLvl := isDelta0_fKPair 0 2 1
  have exists_lvl : ∀ n : M.Carrier, ∃ L : M.Carrier,
      ∀ z : M.Carrier, M.mem z L ↔ M.mem z t ∧ ∃ β q : M.Carrier,
        M.mem β n ∧ M.mem q h ∧ IsKPair M q z β := by
    intro n
    obtain ⟨L, hL⟩ := M.delta0_sep φLvl hD_lvl t (extEnv (fun _ => h) n)
    refine ⟨L, fun z => ?_⟩
    rw [hL]
    simp only [φLvl, SatSet, sat_fKPair, extEnv]
    exact ⟨fun ⟨hzt, β, hβn, q, hqh, hkq⟩ => ⟨hzt, β, q, hβn, hqh, hkq⟩,
      fun ⟨hzt, β, q, hβn, hqh, hkq⟩ => ⟨hzt, β, hβn, q, hqh, hkq⟩⟩
  have lvl_finite : ∀ n : M.Carrier, IsFinOrd M n →
      ∀ L : M.Carrier, (∀ z : M.Carrier, M.mem z L ↔ M.mem z t ∧ ∃ β q : M.Carrier,
        M.mem β n ∧ M.mem q h ∧ IsKPair M q z β) → IsFinite M L := by
    intro n
    induction n using M.wf.induction with
    | h n ih =>
      intro hn L hL
      rcases hn.2.1 with hne | ⟨m, hmn, hm⟩
      · exact isFinite_empty M (fun z hz => by
          obtain ⟨_, β, _, hβn, _, _⟩ := (hL z).mp hz
          exact hne β hβn)
      · obtain ⟨Lm, hLm⟩ := exists_lvl m
        have hfin_Lm : IsFinite M Lm := ih m hmn (finOrd_mem M hn hmn) Lm hLm
        obtain ⟨Pm, hPm, hfin_Pm⟩ := finite_powerSet M Lm hfin_Lm
        refine isFinite_sub M hfin_Pm (fun z hzL => (hPm z).mpr (fun w hwz => ?_))
        obtain ⟨hzt, β, q, hβn, hqh, hkq⟩ := (hL z).mp hzL
        have hwt : M.mem w t := hr.1 z w hzt hwz
        obtain ⟨γ, q', _, hq'h, hkq'⟩ := hr.2.2.1 w hwt
        have hγβ : M.mem γ β := (hr.2.2.2.2 z β q hqh hkq γ).mpr ⟨w, γ, q', hwz, hq'h, hkq', Or.inr rfl⟩
        have hγm : M.mem γ m := by
          rcases (hm β).mp hβn with hβm | rfl
          · exact (ord_mem_isOrd M hn.1 hmn).1 β γ hβm hγβ
          · exact hγβ
        exact (hLm w).mpr ⟨hwt, γ, q', hγm, hq'h, hkq'⟩
  obtain ⟨Lα, hLα⟩ := exists_lvl α
  have hfin_Lα : IsFinite M Lα := lvl_finite α hα Lα hLα
  refine isFinite_sub M hfin_Lα (fun w hwx => ?_)
  have hwt : M.mem w t := hr.1 x w hxt hwx
  obtain ⟨γ, q, _, hqh, hkq⟩ := hr.2.2.1 w hwt
  have hγα : M.mem γ α := (hr.2.2.2.2 x α p_x hpxh hkpx γ).mpr ⟨w, γ, q, hwx, hqh, hkq, Or.inr rfl⟩
  exact (hLα w).mpr ⟨hwt, γ, q, hγα, hqh, hkq⟩

/-- **Q3 (`mo-281548`)**: If an infinite set exists in a `KPModel`, then `ω` exists. -/
private lemma exists_omega_of_infinite (M : KPModel) (hinf : ∃ x : M.Carrier, ¬ IsFinite M x) :
    ∃ w : M.Carrier, IsOmega M w := by
  rcases hinf with ⟨x, hxinf⟩
  obtain ⟨α, hrank⟩ := exists_rank M x
  have hα_not_fin : ¬ IsFinOrd M α := fun hfin => hxinf (finite_of_finOrd_rank M x α hrank hfin)
  have hα_ord : IsOrd M α := by
    rcases hrank with ⟨t, h, p, _, hr, hph, hkp⟩
    obtain ⟨_, α', _, hα'ord, hkp'⟩ := hr.2.1 p hph
    exact (kpair_inj M hkp hkp').2 ▸ hα'ord
  obtain ⟨w, hw⟩ := M.delta0_sep (fFinOrd 0) (isDelta0_fFinOrd 0) α (fun _ => α)
  refine ⟨w, fun z => ?_⟩
  rw [hw, sat_fFinOrd]
  simp only [extEnv]
  refine ⟨fun h => h.2, fun hz => ⟨?_, hz⟩⟩
  rcases ord_trichotomy M hz.1 hα_ord with h | rfl | h
  · exact h
  · exact False.elim (hα_not_fin hz)
  · exact False.elim (hα_not_fin (finOrd_mem M hz h))

private lemma kp_dichotomy (M : KPModel) :
    (∀ x : M.Carrier, IsFinite M x) ∨ (∃ w : M.Carrier, IsOmega M w) := by
  by_cases h : ∀ x : M.Carrier, IsFinite M x
  · exact Or.inl h
  · refine Or.inr (exists_omega_of_infinite M ?_)
    exact Classical.byContradiction (fun hall => h (fun x => Classical.byContradiction (fun hnx => hall ⟨x, hnx⟩)))

private lemma finForm_iff (M : KPModel) (x : M.Carrier) :
    SatSet M.mem (fun _ => x) finForm ↔ IsFinite M x := by
  simp only [finForm, SatSet, sat_fFinOrd, sat_fBij, extEnv, IsFinite]

private lemma exists_inj_finOrd_of_infinite (M : KPModel) {x : M.Carrier} (hx : ¬ IsFinite M x) :
    ∀ n : M.Carrier, IsFinOrd M n → ∃ f : M.Carrier, IsInj M f n x := by
  intro n
  induction n using M.wf.induction with
  | h n ih =>
    intro hn
    rcases hn.2.1 with hne | ⟨m, hmn, hm⟩
    · refine ⟨n, ?_, ?_, ?_, ?_⟩
      · intro p hp; exact False.elim (hne p hp)
      · intro i hi; exact False.elim (hne i hi)
      · intro i _ _ _ _ hi; exact False.elim (hne i hi)
      · intro i _ _ _ _ hi; exact False.elim (hne i hi)
    · obtain ⟨f, h1, h2, h3, h4⟩ := ih m hmn (finOrd_mem M hn hmn)
      -- Range `ran = {y ∈ x : ∃ i ∈ m, ∃ p ∈ f, IsKPair p i y}` is finite, so `∃ a ∈ x, a ∉ ran`
      let φRan : SetForm := .bex 1 (.bex 3 (fKPair 0 1 2))
      obtain ⟨ran, hran⟩ := M.delta0_sep φRan (isDelta0_fKPair 0 1 2) x (extEnv (fun _ => f) m)
      have hran_iff : ∀ y, M.mem y ran ↔ M.mem y x ∧ ∃ i p, M.mem i m ∧ M.mem p f ∧ IsKPair M p i y := by
        intro y; rw [hran]; simp only [φRan, SatSet, sat_fKPair, extEnv]
        exact ⟨fun ⟨hyx, i, him, p, hpf, hkp⟩ => ⟨hyx, i, p, him, hpf, hkp⟩,
          fun ⟨hyx, i, p, him, hpf, hkp⟩ => ⟨hyx, i, him, p, hpf, hkp⟩⟩
      have hfin_ran : IsFinite M ran := by
        refine ⟨m, f, finOrd_mem M hn hmn, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
        · intro p hp
          obtain ⟨i, y, him, hyx, hkp⟩ := h1 p hp
          exact ⟨i, y, him, (hran_iff y).mpr ⟨hyx, i, p, him, hp, hkp⟩, hkp⟩
        · intro i him
          obtain ⟨y, p, hyx, hpf, hkp⟩ := h2 i him
          exact ⟨y, p, (hran_iff y).mpr ⟨hyx, i, p, him, hpf, hkp⟩, hpf, hkp⟩
        · intro i y₁ y₂ p₁ p₂ him hy₁ hy₂ hp₁ hp₂ hkp₁ hkp₂
          exact h3 i y₁ y₂ p₁ p₂ him ((hran_iff y₁).mp hy₁).1 ((hran_iff y₂).mp hy₂).1 hp₁ hp₂ hkp₁ hkp₂
        · intro i₁ i₂ y p₁ p₂ hi₁ hi₂ hy hp₁ hp₂ hkp₁ hkp₂
          exact h4 i₁ i₂ y p₁ p₂ hi₁ hi₂ ((hran_iff y).mp hy).1 hp₁ hp₂ hkp₁ hkp₂
        · intro y hy
          obtain ⟨_, i, p, him, hpf, hkp⟩ := (hran_iff y).mp hy
          exact ⟨i, p, him, hpf, hkp⟩
      have hex_a : ∃ a : M.Carrier, M.mem a x ∧ ¬ M.mem a ran := by
        apply Classical.byContradiction
        intro hno
        have heq : x = ran := M.ext _ _ (fun y => ⟨fun hyx =>
          Classical.byContradiction (fun hnr => hno ⟨y, hyx, hnr⟩), fun hyr => ((hran_iff y).mp hyr).1⟩)
        exact hx (heq ▸ hfin_ran)
      rcases hex_a with ⟨a, hax, hanran⟩
      obtain ⟨p₀, hkp₀⟩ := exists_kpair M m a
      obtain ⟨g, hg⟩ := exists_insert M f p₀
      refine ⟨g, ?_, ?_, ?_, ?_⟩
      · intro p hp
        rcases (hg p).mp hp with hpf | rfl
        · obtain ⟨i, y, him, hyx, hkp⟩ := h1 p hpf
          exact ⟨i, y, (hm i).mpr (Or.inl him), hyx, hkp⟩
        · exact ⟨m, a, (hm m).mpr (Or.inr rfl), hax, hkp₀⟩
      · intro i hin
        rcases (hm i).mp hin with him | rfl
        · obtain ⟨y, p, hyx, hpf, hkp⟩ := h2 i him
          exact ⟨y, p, hyx, (hg p).mpr (Or.inl hpf), hkp⟩
        · exact ⟨a, p₀, hax, (hg p₀).mpr (Or.inr rfl), hkp₀⟩
      · intro i y₁ y₂ p₁ p₂ hin hy₁ hy₂ hp₁ hp₂ hkp₁ hkp₂
        rcases (hg p₁).mp hp₁ with hp1 | rfl <;> rcases (hg p₂).mp hp₂ with hp2 | rfl
        · obtain ⟨i', _, hi'm, _, hkp1'⟩ := h1 p₁ hp1
          exact h3 i y₁ y₂ p₁ p₂ ((kpair_inj M hkp₁ hkp1').1 ▸ hi'm) hy₁ hy₂ hp1 hp2 hkp₁ hkp₂
        · obtain ⟨i', _, hi'm, _, hkp1'⟩ := h1 p₁ hp1
          have e1 : i = i' := (kpair_inj M hkp₁ hkp1').1
          have e2 : i = m := (kpair_inj M hkp₂ hkp₀).1
          subst e1; subst e2
          exact False.elim (mem_irrefl M i hi'm)
        · obtain ⟨i', _, hi'm, _, hkp2'⟩ := h1 p₂ hp2
          have e1 : i = i' := (kpair_inj M hkp₂ hkp2').1
          have e2 : i = m := (kpair_inj M hkp₁ hkp₀).1
          subst e1; subst e2
          exact False.elim (mem_irrefl M i hi'm)
        · exact (kpair_inj M hkp₁ hkp₂).2
      · intro i₁ i₂ y p₁ p₂ hi₁ hi₂ hy hp₁ hp₂ hkp₁ hkp₂
        rcases (hg p₁).mp hp₁ with hp1 | rfl <;> rcases (hg p₂).mp hp₂ with hp2 | rfl
        · obtain ⟨i₁', _, hi₁'m, _, hkp1'⟩ := h1 p₁ hp1
          obtain ⟨i₂', _, hi₂'m, _, hkp2'⟩ := h1 p₂ hp2
          exact h4 i₁ i₂ y p₁ p₂ ((kpair_inj M hkp₁ hkp1').1 ▸ hi₁'m)
            ((kpair_inj M hkp₂ hkp2').1 ▸ hi₂'m) hy hp1 hp2 hkp₁ hkp₂
        · obtain ⟨i₁', y₁', hi₁'m, _, hkp1'⟩ := h1 p₁ hp1
          have ⟨e1, e2⟩ := kpair_inj M hkp₁ hkp1'
          have ⟨_, e4⟩ := kpair_inj M hkp₂ hkp₀
          exact False.elim (hanran ((hran_iff a).mpr ⟨hax, i₁', p₁, hi₁'m, hp1, e4 ▸ e2 ▸ hkp1'⟩))
        · obtain ⟨i₂', y₂', hi₂'m, _, hkp2'⟩ := h1 p₂ hp2
          have ⟨e1, e2⟩ := kpair_inj M hkp₂ hkp2'
          have ⟨_, e4⟩ := kpair_inj M hkp₁ hkp₀
          exact False.elim (hanran ((hran_iff a).mpr ⟨hax, i₂', p₂, hi₂'m, hp2, e4 ▸ e2 ▸ hkp2'⟩))
        · exact (kpair_inj M hkp₁ hkp₂).1

/-- **Q1 (`mo-281548`)**: `infForm` is a syntactic `Σ₁` formula defining infinitude in every `KPModel`. -/
private lemma infForm_iff (M : KPModel) (x : M.Carrier) :
    SatSet M.mem (fun _ => x) infForm ↔ ¬ IsFinite M x := by
  simp only [infForm, SatSet, sat_fOmega, sat_fInj, extEnv]
  constructor
  · rintro ⟨w, F, hw, hall⟩ ⟨k, g, hk, hg⟩
    obtain ⟨m, hm⟩ := exists_succ M k
    have hmw : M.mem m w := (hw m).mpr (finOrd_succ M hk hm)
    obtain ⟨f, _, hfinj⟩ := hall m hmw
    exact no_inj_succ_of_bij M k hk x g hg m hm ⟨f, hfinj⟩
  · intro hxinf
    obtain ⟨w, hw⟩ := exists_omega_of_infinite M ⟨x, hxinf⟩
    have hcoll : ∀ n : M.Carrier, M.mem n w →
        ∃ f : M.Carrier, SatSet M.mem (extEnv (extEnv (fun _ => x) n) f) (fInj 0 1 2) := by
      intro n hnw
      obtain ⟨f, hf⟩ := exists_inj_finOrd_of_infinite M hxinf n ((hw n).mp hnw)
      exact ⟨f, (sat_fInj M _ 0 1 2).mpr hf⟩
    obtain ⟨F, hF⟩ := M.delta0_coll (fInj 0 1 2) (isDelta0_fInj 0 1 2) w (fun _ => x) hcoll
    refine ⟨w, F, hw, fun n hnw => ?_⟩
    obtain ⟨f, hfF, hf⟩ := hF n hnw
    exact ⟨f, hfF, (sat_fInj M _ 0 1 2).mp hf⟩

private lemma omega_not_finite (M : KPModel) {w : M.Carrier} (hw : IsOmega M w) : ¬ IsFinite M w := by
  intro ⟨k, g, hk, hg⟩
  obtain ⟨m, hm⟩ := exists_succ M k
  -- Build the identity injection `id_m : m ↪ w` via `Δ₀`-Collection on `m`
  let φDiag : SetForm := fKPair 0 1 1
  have hcoll : ∀ i : M.Carrier, M.mem i m →
      ∃ p : M.Carrier, SatSet M.mem (extEnv (extEnv (fun _ => w) i) p) φDiag := by
    intro i _
    obtain ⟨p, hkp⟩ := exists_kpair M i i
    exact ⟨p, (sat_fKPair M _ 0 1 1).mpr hkp⟩
  obtain ⟨B, hB⟩ := M.delta0_coll φDiag (isDelta0_fKPair 0 1 1) m (fun _ => w) hcoll
  let φId : SetForm := .bex 1 (fKPair 1 0 0)
  obtain ⟨fid, hfid⟩ := M.delta0_sep φId (isDelta0_fKPair 1 0 0) B (fun _ => m)
  have hfid_iff : ∀ p, M.mem p fid ↔ ∃ i, M.mem i m ∧ IsKPair M p i i := by
    intro p; rw [hfid]; simp only [φId, SatSet, sat_fKPair, extEnv]
    refine ⟨fun ⟨_, i, him, hkp⟩ => ⟨i, him, hkp⟩, fun ⟨i, him, hkp⟩ => ?_⟩
    obtain ⟨p', hp'B, hkp'⟩ := hB i him
    have heq : p = p' := kpair_eq M hkp ((sat_fKPair M _ 0 1 1).mp hkp')
    exact ⟨heq ▸ hp'B, i, him, hkp⟩
  have hmw : IsSub M m w := fun i him => (hw i).mpr (finOrd_mem M (finOrd_succ M hk hm) him)
  refine no_inj_succ_of_bij M k hk w g hg m hm ⟨fid, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, him, hkp⟩ := (hfid_iff p).mp hp
    exact ⟨i, i, him, hmw i him, hkp⟩
  · intro i him
    obtain ⟨p, hkp⟩ := exists_kpair M i i
    exact ⟨i, p, hmw i him, (hfid_iff p).mpr ⟨i, him, hkp⟩, hkp⟩
  · intro i y₁ y₂ p₁ p₂ _ _ _ hp₁ hp₂ hkp₁ hkp₂
    obtain ⟨i₁, _, hk1⟩ := (hfid_iff p₁).mp hp₁
    obtain ⟨i₂, _, hk2⟩ := (hfid_iff p₂).mp hp₂
    have ⟨a1, b1⟩ := kpair_inj M hkp₁ hk1
    have ⟨a2, b2⟩ := kpair_inj M hkp₂ hk2
    rw [b1, ← a1, b2, ← a2]
  · intro i₁ i₂ y p₁ p₂ _ _ _ hp₁ hp₂ hkp₁ hkp₂
    obtain ⟨j₁, _, hk1⟩ := (hfid_iff p₁).mp hp₁
    obtain ⟨j₂, _, hk2⟩ := (hfid_iff p₂).mp hp₂
    have ⟨a1, b1⟩ := kpair_inj M hkp₁ hk1
    have ⟨a2, b2⟩ := kpair_inj M hkp₂ hk2
    rw [a1, ← b1, a2, ← b2]

/-! ## Section 5: Concrete Model 1 — Ackermann's Hereditarily Finite Sets (`HFModel`) -/

private def hfMem (a b : Nat) : Prop := Nat.testBit b a = true

private lemma hfMem_lt {a b : Nat} (h : hfMem a b) : a < b := by
  unfold hfMem at h
  have h1 : 0 < b / 2 ^ a := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow] at h
    by_cases h0 : b / 2 ^ a = 0
    · rw [h0] at h; cases h
    · exact Nat.pos_of_ne_zero h0
  have hpow : 2 ^ a ≤ b := by
    have := Nat.mul_le_mul_right (2 ^ a) h1
    have hle := Nat.div_mul_le_self b (2 ^ a)
    omega
  have ha_lt : a < 2 ^ a := Nat.lt_two_pow_self
  omega

private noncomputable def hfFilter (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | k + 1 => (if Classical.propDecidable (P k) |>.decide then (1 <<< k) else 0) ||| hfFilter P k

private lemma testBit_one_shiftLeft (k i : Nat) :
    Nat.testBit (1 <<< k) i = decide (i = k) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : k ≤ i
  · simp only [decide_eq_true h, Bool.true_and]
    by_cases heq : i = k
    · subst heq; simp
    · have hpos : 0 < i - k := by omega
      have hgt : i - k ≥ 1 := hpos
      have : Nat.testBit 1 (i - k) = false := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have h2 : 2 ≤ 2 ^ (i - k) := by
          calc 2 = 2 ^ 1 := rfl
            _ ≤ 2 ^ (i - k) := Nat.pow_le_pow_right (by omega) hgt
        have hdiv : 1 / 2 ^ (i - k) = 0 := Nat.div_eq_of_lt (by omega)
        rw [hdiv]; rfl
      rw [this]
      simp [heq]
  · have hne : i ≠ k := by omega
    simp [h, hne]

private lemma hfFilter_testBit (P : Nat → Prop) (n i : Nat) :
    Nat.testBit (hfFilter P n) i = true ↔ i < n ∧ P i := by
  induction n with
  | zero => simp [hfFilter]
  | succ k ih =>
    simp only [hfFilter, Nat.testBit_or, Bool.or_eq_true, ih]
    constructor
    · rintro (hl | ⟨hlt, hP⟩)
      · by_cases hPk : P k
        · simp only [hPk, decide_true, ↓reduceIte, testBit_one_shiftLeft, decide_eq_true_eq] at hl
          subst hl
          exact ⟨Nat.lt_succ_self _, hPk⟩
        · simp only [hPk, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit] at hl
      · exact ⟨Nat.lt_succ_of_lt hlt, hP⟩
    · rintro ⟨hlt, hPi⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | rfl
      · exact Or.inr ⟨h, hPi⟩
      · left
        simp only [hPi, decide_true, ↓reduceIte, testBit_one_shiftLeft]

private noncomputable def hfCollAux (a : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => (if Nat.testBit a k then (1 <<< f k) else 0) ||| hfCollAux a f k

private lemma hfCollAux_mem (a : Nat) (f : Nat → Nat) (n k : Nat)
    (hk : k < n) (hka : Nat.testBit a k = true) :
    Nat.testBit (hfCollAux a f n) (f k) = true := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ hk)
  | succ m ih =>
    simp only [hfCollAux, Nat.testBit_or, Bool.or_eq_true]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | rfl
    · exact Or.inr (ih h)
    · left
      simp only [hka, ↓reduceIte, testBit_one_shiftLeft, decide_eq_true_eq]

private noncomputable def HFModel : KPModel where
  Carrier := Nat
  mem := hfMem
  ext := fun x y h => Nat.eq_of_testBit_eq (fun i => by
    cases hx : Nat.testBit x i <;> cases hy : Nat.testBit y i
    · rfl
    · exact False.elim (by have := (h i).mpr hy; rw [hfMem, hx] at this; cases this)
    · exact False.elim (by have := (h i).mp hx; rw [hfMem, hy] at this; cases this)
    · rfl)
  empty_ax := ⟨0, fun z hz => by simp [hfMem] at hz⟩
  pair_ax := fun a b => ⟨(1 <<< a) ||| (1 <<< b), fun z => by
    simp only [hfMem, Nat.testBit_or, Bool.or_eq_true, testBit_one_shiftLeft, decide_eq_true_eq]⟩
  union_ax := fun a => ⟨hfFilter (fun z => ∃ y, hfMem y a ∧ hfMem z y) a, fun z => by
    rw [hfMem, hfFilter_testBit]
    exact ⟨fun ⟨_, h⟩ => h, fun ⟨y, hya, hzy⟩ => ⟨Nat.lt_trans (hfMem_lt hzy) (hfMem_lt hya), y, hya, hzy⟩⟩⟩
  delta0_sep := fun φ _ a ρ =>
    ⟨hfFilter (fun z => hfMem z a ∧ SatSet hfMem (extEnv ρ z) φ) a, fun z => by
      rw [hfMem, hfFilter_testBit]
      exact ⟨fun ⟨_, h⟩ => h, fun ⟨hza, hsat⟩ => ⟨hfMem_lt hza, hza, hsat⟩⟩⟩
  delta0_coll := fun φ _ a ρ htot =>
    let f : Nat → Nat := fun x =>
      if hx : Nat.testBit a x = true then Classical.choose (htot x hx) else 0
    ⟨hfCollAux a f a, fun x hxa => by
      have hspec : SatSet hfMem (extEnv (extEnv ρ x) (f x)) φ := by
        simp only [f, show Nat.testBit a x = true from hxa, ↓reduceDIte]
        exact Classical.choose_spec (htot x hxa)
      exact ⟨f x, hfCollAux_mem a f a x (hfMem_lt hxa) hxa, hspec⟩⟩
  wf := Subrelation.wf (fun h => hfMem_lt h) Nat.lt_wfRel.wf

private lemma hfModel_all_finite (x : Nat) : IsFinite HFModel x := by
  have aux : ∀ k x : Nat, (∀ i : Nat, hfMem i x → i < k) → IsFinite HFModel x := by
    intro k
    induction k with
    | zero =>
      intro x hx
      exact isFinite_empty HFModel (fun z hz => Nat.not_lt_zero _ (hx z hz))
    | succ k ih =>
      intro x hx
      let x' := hfFilter (fun z => hfMem z x ∧ z < k) k
      have hx'_fin : IsFinite HFModel x' := ih x' (fun i hi => ((hfFilter_testBit _ k i).mp hi).1)
      by_cases hkx : hfMem k x
      · refine isFinite_insert HFModel (a := k) hx'_fin (fun (z : Nat) => ?_)
        change hfMem z x ↔ hfMem z x' ∨ z = k
        have hfx : hfMem z x' ↔ z < k ∧ (hfMem z x ∧ z < k) := hfFilter_testBit _ k z
        rw [hfx]
        constructor
        · intro hzx
          have hlt := hx z hzx
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | rfl
          · exact Or.inl ⟨h, hzx, h⟩
          · exact Or.inr rfl
        · rintro (⟨_, hzx, _⟩ | rfl)
          · exact hzx
          · exact hkx
      · have heq : x = x' := HFModel.ext x x' (fun (z : Nat) => by
          change hfMem z x ↔ hfMem z x'
          have hfx : hfMem z x' ↔ z < k ∧ (hfMem z x ∧ z < k) := hfFilter_testBit _ k z
          rw [hfx]
          constructor
          · intro hzx
            have hlt := hx z hzx
            have hne : z ≠ k := fun e => hkx (e ▸ hzx)
            have hzk : z < k := by omega
            exact ⟨hzk, hzx, hzk⟩
          · exact fun ⟨_, hzx, _⟩ => hzx)
        exact heq ▸ hx'_fin
  exact aux x x (fun _ h => hfMem_lt h)

/-! ## Section 6: Concrete Model 2 — Hereditarily Countable Sets (`HSetModel`) -/

private inductive HSet : Type
  | mk (p : Nat → Bool) (f : (n : Nat) → p n = true → HSet) : HSet

private def HSetEq : HSet → HSet → Prop
  | .mk p f, .mk q g =>
    (∀ (n : Nat) (hn : p n = true), ∃ (m : Nat) (hm : q m = true), HSetEq (f n hn) (g m hm))
    ∧ (∀ (m : Nat) (hm : q m = true), ∃ (n : Nat) (hn : p n = true), HSetEq (f n hn) (g m hm))

private lemma hEq_refl (x : HSet) : HSetEq x x := by
  cases x with
  | mk p f =>
    exact ⟨fun n hn => ⟨n, hn, hEq_refl (f n hn)⟩, fun m hm => ⟨m, hm, hEq_refl (f m hm)⟩⟩

private lemma hEq_symm {x y : HSet} (h : HSetEq x y) : HSetEq y x := by
  cases x with
  | mk p f =>
    cases y with
    | mk q g =>
      exact ⟨fun m hm => let ⟨n, hn, hab⟩ := h.2 m hm; ⟨n, hn, hEq_symm hab⟩,
        fun n hn => let ⟨m, hm, hab⟩ := h.1 n hn; ⟨m, hm, hEq_symm hab⟩⟩

private lemma hEq_trans {x y z : HSet} (h1 : HSetEq x y) (h2 : HSetEq y z) : HSetEq x z := by
  cases x with
  | mk p f =>
    cases y with
    | mk q g =>
      cases z with
      | mk r k =>
        refine ⟨fun n hn => ?_, fun l hl => ?_⟩
        · obtain ⟨m, hm, hab⟩ := h1.1 n hn
          obtain ⟨l, hl, hbc⟩ := h2.1 m hm
          exact ⟨l, hl, hEq_trans hab hbc⟩
        · obtain ⟨m, hm, hbc⟩ := h2.2 l hl
          obtain ⟨n, hn, hab⟩ := h1.2 m hm
          exact ⟨n, hn, hEq_trans hab hbc⟩

private instance hsetSetoid : Setoid HSet where
  r := HSetEq
  iseqv := ⟨hEq_refl, hEq_symm, hEq_trans⟩

private abbrev HQuot : Type := Quotient hsetSetoid

private noncomputable def hRep (q : HQuot) : HSet :=
  Classical.choose (Quotient.exists_rep q)

private lemma hRep_eq (q : HQuot) : Quotient.mk hsetSetoid (hRep q) = q :=
  Classical.choose_spec (Quotient.exists_rep q)

private def hMemRaw (x : HSet) : HSet → Prop
  | .mk q g => ∃ (m : Nat) (hm : q m = true), HSetEq x (g m hm)

private lemma hMemRaw_resp {x₁ x₂ y₁ y₂ : HSet} (hx : HSetEq x₁ x₂) (hy : HSetEq y₁ y₂) :
    hMemRaw x₁ y₁ = hMemRaw x₂ y₂ := by
  cases y₁ with
  | mk q₁ g₁ =>
    cases y₂ with
    | mk q₂ g₂ =>
      apply propext
      constructor
      · rintro ⟨m, hm, hxa⟩
        obtain ⟨k, hk, hab⟩ := hy.1 m hm
        exact ⟨k, hk, hEq_trans (hEq_symm hx) (hEq_trans hxa hab)⟩
      · rintro ⟨k, hk, hxb⟩
        obtain ⟨m, hm, hab⟩ := hy.2 k hk
        exact ⟨m, hm, hEq_trans hx (hEq_trans hxb (hEq_symm hab))⟩

private def hMem : HQuot → HQuot → Prop :=
  Quotient.lift₂ hMemRaw (fun _ _ _ _ hx hy => hMemRaw_resp hx hy)

private def hPairNat (a b : Nat) : Nat := ((a + b) * (a + b + 1)) / 2 + b

private def hFindDiag (fuel s r : Nat) : Nat × Nat :=
  match fuel with
  | 0 => (0, r)
  | f + 1 =>
    if r ≤ s then (s - r, r)
    else hFindDiag f (s + 1) (r - (s + 1))

private def hUnpair (n : Nat) : Nat × Nat := hFindDiag (n + 1) 0 n

private lemma two_mul_triH (k : Nat) : 2 * ((k * (k + 1)) / 2) = k * (k + 1) := by
  induction k with
  | zero => rfl
  | succ n ih =>
    have hmul : (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) := by
      rw [Nat.mul_succ, Nat.succ_mul]; omega
    rw [hmul, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]; omega

private lemma triH_succ (k : Nat) : ((k + 1) * (k + 2)) / 2 = (k * (k + 1)) / 2 + (k + 1) := by
  have h1 := two_mul_triH (k + 1)
  have h2 := two_mul_triH k
  have hmul : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by
    rw [Nat.mul_succ, Nat.succ_mul]; omega
  omega

private lemma hFindDiag_spec (d : Nat) :
    ∀ (fuel s b : Nat), d < fuel → b ≤ s + d →
      hFindDiag fuel s ((s + d) * (s + d + 1) / 2 - s * (s + 1) / 2 + b) = (s + d - b, b) := by
  induction d with
  | zero =>
    intro fuel s b hf hb
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ hf)
    | succ f =>
      have hb' : b ≤ s := by omega
      simp only [Nat.add_zero, Nat.sub_self, Nat.zero_add, hFindDiag, hb', ↓reduceIte]
  | succ d ih =>
    intro fuel s b hf hb
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ hf)
    | succ f =>
      have hstep : (s + 1) * (s + 2) / 2 = s * (s + 1) / 2 + (s + 1) := triH_succ s
      have hge : s * (s + 1) / 2 + (s + 1) ≤ (s + (d + 1)) * (s + (d + 1) + 1) / 2 := by
        have h1 := two_mul_triH (s + 1)
        have h2 := two_mul_triH (s + (d + 1))
        have hle : (s + 1) * (s + 2) ≤ (s + (d + 1)) * (s + (d + 1) + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
        omega
      have hnotle : ¬ ((s + (d + 1)) * (s + (d + 1) + 1) / 2 - s * (s + 1) / 2 + b ≤ s) := by omega
      simp only [hFindDiag, hnotle, ↓reduceIte]
      have hsub : (s + (d + 1)) * (s + (d + 1) + 1) / 2 - s * (s + 1) / 2 + b - (s + 1) =
          ((s + 1) + d) * ((s + 1) + d + 1) / 2 - (s + 1) * ((s + 1) + 1) / 2 + b := by
        have heq1 : s + (d + 1) = (s + 1) + d := by omega
        have heq2 : (s + 1) + 1 = s + 2 := by omega
        rw [heq1] at hge ⊢
        rw [heq2]
        omega
      rw [hsub, ih f (s + 1) b (by omega) (by omega)]
      have heq2 : s + 1 + d - b = s + (d + 1) - b := by omega
      rw [heq2]

private lemma hUnpair_hPairNat (a b : Nat) : hUnpair (hPairNat a b) = (a, b) := by
  unfold hUnpair hPairNat
  have hle : a + b ≤ ((a + b) * (a + b + 1)) / 2 := by
    have h2 := two_mul_triH (a + b)
    have hsq : 2 * (a + b) ≤ (a + b) * (a + b + 1) := by
      cases h : a + b with
      | zero => omega
      | succ k =>
        have hmul : (k + 1) * 2 ≤ (k + 1) * (k + 1 + 1) := Nat.mul_le_mul_left (k + 1) (by omega)
        have hcomm : 2 * (k + 1) = (k + 1) * 2 := Nat.mul_comm 2 (k + 1)
        omega
    omega
  have h := hFindDiag_spec (a + b) (((a + b) * (a + b + 1)) / 2 + b + 1) 0 b (by omega) (by omega)
  simp only [Nat.zero_add, Nat.zero_mul, Nat.zero_div, Nat.sub_zero] at h
  rw [h]
  have ha : a + b - b = a := by omega
  rw [ha]

private def hEmpty : HSet :=
  .mk (fun _ => false) (fun _ h => Bool.noConfusion h)

private def hPair (a b : HSet) : HSet :=
  .mk (fun n => decide (n < 2)) (fun n _ => if n = 0 then a else b)

private def hUnionPred : HSet → Nat → Bool
  | .mk p f => fun k =>
      if h1 : p (hUnpair k).1 = true then
        match f (hUnpair k).1 h1 with
        | .mk q _ => q (hUnpair k).2
      else false

private def hUnion (x : HSet) : HSet :=
  match x with
  | .mk p f =>
    .mk (hUnionPred (.mk p f)) (fun k hk =>
      match h1 : p (hUnpair k).1, hk with
      | true, hk =>
        match h2 : f (hUnpair k).1 h1, hk with
        | .mk q g, hk =>
          have hq : q (hUnpair k).2 = true := by
            simp only [hUnionPred, h1, ↓reduceDIte, h2] at hk
            exact hk
          g (hUnpair k).2 hq
      | false, hk => by
        simp only [hUnionPred, h1, Bool.false_eq_true, ↓reduceDIte] at hk)

private lemma hMem_acc (x : HSet) : Acc hMem (Quotient.mk hsetSetoid x) := by
  cases x with
  | mk p f =>
    apply Acc.intro
    intro y hy
    induction y using Quotient.ind with
    | _ y =>
      obtain ⟨n, hn, hya⟩ := hy
      have hEqQ : Quotient.mk hsetSetoid y = Quotient.mk hsetSetoid (f n hn) := Quotient.sound hya
      rw [hEqQ]
      exact hMem_acc (f n hn)

private noncomputable def HSetModel : KPModel where
  Carrier := HQuot
  mem := hMem
  ext := fun x y h => by
    induction x using Quotient.ind with
    | _ x =>
      induction y using Quotient.ind with
      | _ y =>
        apply Quotient.sound
        cases x with
        | mk p f =>
          cases y with
          | mk q g =>
            refine ⟨fun n hn => ?_, fun m hm => ?_⟩
            · exact (h (Quotient.mk hsetSetoid (f n hn))).mp ⟨n, hn, hEq_refl _⟩
            · obtain ⟨n, hn, heq⟩ := (h (Quotient.mk hsetSetoid (g m hm))).mpr ⟨m, hm, hEq_refl _⟩
              exact ⟨n, hn, hEq_symm heq⟩
  empty_ax := ⟨Quotient.mk hsetSetoid hEmpty, fun z hz => by
    induction z using Quotient.ind with
    | _ z => rcases hz with ⟨_, hc, _⟩; cases hc⟩
  pair_ax := fun a b => by
    induction a using Quotient.ind with
    | _ a =>
      induction b using Quotient.ind with
      | _ b =>
        refine ⟨Quotient.mk hsetSetoid (hPair a b), fun z => ?_⟩
        induction z using Quotient.ind with
        | _ z =>
          change hMemRaw z (hPair a b) ↔
            Quotient.mk hsetSetoid z = Quotient.mk hsetSetoid a ∨
            Quotient.mk hsetSetoid z = Quotient.mk hsetSetoid b
          constructor
          · rintro ⟨m, hm, hzy⟩
            cases m with
            | zero => exact Or.inl (Quotient.sound hzy)
            | succ m => exact Or.inr (Quotient.sound hzy)
          · rintro (h | h)
            · exact ⟨0, rfl, Quotient.exact h⟩
            · exact ⟨1, rfl, Quotient.exact h⟩
  union_ax := fun a => by
    induction a using Quotient.ind with
    | _ a =>
      cases a with
      | mk p f =>
        refine ⟨Quotient.mk hsetSetoid (hUnion (.mk p f)), fun z => ?_⟩
        induction z using Quotient.ind with
        | _ z =>
          change hMemRaw z (hUnion (.mk p f)) ↔
            ∃ y : HQuot, hMem y (Quotient.mk hsetSetoid (.mk p f)) ∧ hMem (Quotient.mk hsetSetoid z) y
          constructor
          · rintro ⟨k, hk, hzc⟩
            have hk0 : hUnionPred (.mk p f) k = true := hk
            dsimp only [hUnion] at hk hzc
            split at hzc
            next h1 =>
              split at hzc
              next q g h2 =>
                refine ⟨Quotient.mk hsetSetoid (.mk q g), ⟨(hUnpair k).1, h1, h2 ▸ hEq_refl _⟩,
                  ⟨(hUnpair k).2, ?_, hzc⟩⟩
                simp only [hUnionPred, h1, ↓reduceDIte, h2] at hk0
                exact hk0
            next h1 => simp only [hUnionPred, h1, Bool.false_eq_true, ↓reduceDIte] at hk0
          · rintro ⟨y, hy, hzy⟩
            induction y using Quotient.ind with
            | _ y =>
              obtain ⟨n, hn, hyb⟩ := hy
              cases hfn : f n hn with
              | mk q g =>
                have hzb : hMemRaw z (.mk q g) := by
                  have hEqQ : Quotient.mk hsetSetoid y = Quotient.mk hsetSetoid (.mk q g) :=
                    Quotient.sound (hfn ▸ hyb)
                  rw [hEqQ] at hzy
                  exact hzy
                obtain ⟨m, hm, hzc⟩ := hzb
                have hpk : hUnionPred (.mk p f) (hPairNat n m) = true := by
                  simp only [hUnionPred, hUnpair_hPairNat, hn, ↓reduceDIte, hfn, hm]
                refine ⟨hPairNat n m, hpk, ?_⟩
                dsimp only [hUnion]
                split
                next h1 =>
                  split
                  next q' g' h2 =>
                    have hpair : hUnpair (hPairNat n m) = (n, m) := hUnpair_hPairNat n m
                    have heq1 : f (hUnpair (hPairNat n m)).1 h1 = .mk q g := by
                      generalize hq1 : (hUnpair (hPairNat n m)).1 = n' at h1 ⊢
                      have : n' = n := by rw [← hq1, hpair]
                      subst this; exact hfn
                    have heq2 : HSet.mk q' g' = HSet.mk q g := h2.symm.trans heq1
                    cases heq2
                    have heqm : (hUnpair (hPairNat n m)).2 = m := by rw [hpair]
                    have aux : ∀ (m' : Nat) (hm' : q m' = true), m' = m → HSetEq z (g m' hm') := by
                      rintro _ _ rfl; exact hzc
                    exact aux _ _ heqm
                next h1 =>
                  rw [hUnpair_hPairNat] at h1
                  rw [hn] at h1
                  cases h1
  delta0_sep := fun φ _ a ρ => by
    induction a using Quotient.ind with
    | _ a =>
      cases a with
      | mk p f =>
        let q : Nat → Bool := fun n =>
          if hn : p n = true then
            (Classical.propDecidable (SatSet hMem (extEnv ρ (Quotient.mk hsetSetoid (f n hn))) φ)).decide
          else false
        let g : (n : Nat) → q n = true → HSet := fun n hqn =>
          have hn : p n = true := by
            by_cases h : p n = true
            · exact h
            · simp only [q, h] at hqn; cases hqn
          f n hn
        refine ⟨Quotient.mk hsetSetoid (.mk q g), fun z => ?_⟩
        induction z using Quotient.ind with
        | _ z =>
          change hMemRaw z (.mk q g) ↔
            hMemRaw z (.mk p f) ∧ SatSet hMem (extEnv ρ (Quotient.mk hsetSetoid z)) φ
          constructor
          · rintro ⟨n, hqn, hzy⟩
            have hn : p n = true := by
              by_cases h : p n = true
              · exact h
              · simp only [q, h] at hqn; cases hqn
            have hsat : SatSet hMem (extEnv ρ (Quotient.mk hsetSetoid (f n hn))) φ := by
              simp only [q, hn, ↓reduceDIte, decide_eq_true_eq] at hqn
              exact hqn
            have heqQ : Quotient.mk hsetSetoid z = Quotient.mk hsetSetoid (f n hn) := Quotient.sound hzy
            exact ⟨⟨n, hn, hzy⟩, heqQ ▸ hsat⟩
          · rintro ⟨⟨n, hn, hzw⟩, hsat⟩
            have heqQ : Quotient.mk hsetSetoid z = Quotient.mk hsetSetoid (f n hn) := Quotient.sound hzw
            have hsatw : SatSet hMem (extEnv ρ (Quotient.mk hsetSetoid (f n hn))) φ := heqQ ▸ hsat
            have hqn : q n = true := by simp only [q, hn, ↓reduceDIte, hsatw, decide_true]
            exact ⟨n, hqn, hzw⟩
  delta0_coll := fun φ _ a ρ htot => by
    induction a using Quotient.ind with
    | _ a =>
      cases a with
      | mk p f =>
        let g : (n : Nat) → p n = true → HSet := fun n hn =>
          hRep (Classical.choose (htot (Quotient.mk hsetSetoid (f n hn)) ⟨n, hn, hEq_refl _⟩))
        refine ⟨Quotient.mk hsetSetoid (.mk p g), fun x hx => ?_⟩
        induction x using Quotient.ind with
        | _ x =>
          obtain ⟨n, hn, hxx'⟩ := hx
          let y := Classical.choose (htot (Quotient.mk hsetSetoid (f n hn)) ⟨n, hn, hEq_refl _⟩)
          have hysat : SatSet hMem (extEnv (extEnv ρ (Quotient.mk hsetSetoid (f n hn))) y) φ :=
            Classical.choose_spec (htot (Quotient.mk hsetSetoid (f n hn)) ⟨n, hn, hEq_refl _⟩)
          have hEqQ : Quotient.mk hsetSetoid x = Quotient.mk hsetSetoid (f n hn) := Quotient.sound hxx'
          refine ⟨y, ?_, hEqQ ▸ hysat⟩
          have hy_out : Quotient.mk hsetSetoid (hRep y) = y := hRep_eq y
          rw [← hy_out]
          exact ⟨n, hn, hEq_refl _⟩
  wf := ⟨fun x => by induction x using Quotient.ind with | _ x => exact hMem_acc x⟩

private def hNat : Nat → HSet
  | 0 => hEmpty
  | n + 1 => .mk (fun k => decide (k ≤ n)) (fun k hk =>
      have : k < n + 1 := Nat.lt_succ_of_le (decide_eq_true_eq.mp hk)
      hNat k)

private lemma hNat_mem_iff (n : Nat) (z : HSet) :
    hMemRaw z (hNat n) ↔ ∃ k < n, HSetEq z (hNat k) := by
  cases n with
  | zero =>
    rw [hNat]
    constructor
    · rintro ⟨_, hc, _⟩; cases hc
    · rintro ⟨_, hk, _⟩; exact False.elim (Nat.not_lt_zero _ hk)
  | succ n =>
    rw [hNat]
    constructor
    · rintro ⟨k, hk, hzk⟩
      have hle : k ≤ n := decide_eq_true_eq.mp hk
      exact ⟨k, Nat.lt_succ_of_le hle, hzk⟩
    · rintro ⟨k, hk, hzk⟩
      have hle : k ≤ n := Nat.lt_succ_iff.mp hk
      exact ⟨k, decide_eq_true hle, hzk⟩

private lemma hNat_succOf (n : Nat) :
    IsSuccOf HSetModel (Quotient.mk hsetSetoid (hNat (n + 1))) (Quotient.mk hsetSetoid (hNat n)) := by
  intro z
  induction z using Quotient.ind with
  | _ z =>
    change hMemRaw z (hNat (n + 1)) ↔
      hMemRaw z (hNat n) ∨ Quotient.mk hsetSetoid z = Quotient.mk hsetSetoid (hNat n)
    rw [hNat_mem_iff, hNat_mem_iff]
    constructor
    · rintro ⟨k, hk, hzk⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | rfl
      · exact Or.inl ⟨k, h, hzk⟩
      · exact Or.inr (Quotient.sound hzk)
    · rintro (⟨k, hk, hzk⟩ | heq)
      · exact ⟨k, Nat.lt_succ_of_lt hk, hzk⟩
      · exact ⟨n, Nat.lt_succ_self n, Quotient.exact heq⟩

private lemma hNat_isFinOrd (n : Nat) : IsFinOrd HSetModel (Quotient.mk hsetSetoid (hNat n)) := by
  induction n with
  | zero =>
    exact finOrd_empty HSetModel (fun z hz => by
      induction z using Quotient.ind with
      | _ z => exact (hNat_mem_iff 0 z).mp hz |>.elim (fun _ ⟨h, _⟩ => Nat.not_lt_zero _ h))
  | succ n ih => exact finOrd_succ HSetModel ih (hNat_succOf n)

private def hOmega : HQuot := Quotient.mk hsetSetoid (.mk (fun _ => true) (fun n _ => hNat n))

private lemma hOmega_isOmega : IsOmega HSetModel hOmega := by
  rw [← sat_fOmega HSetModel (fun _ => hOmega) 0]
  simp only [fOmega, SatSet, sat_fEmpty, sat_fFinOrd, sat_fSuccOf, extEnv]
  refine ⟨⟨Quotient.mk hsetSetoid (hNat 0), ⟨0, rfl, hEq_refl _⟩, fun z hz => by
    induction z using Quotient.ind with
    | _ z => exact (hNat_mem_iff 0 z).mp hz |>.elim (fun _ ⟨h, _⟩ => Nat.not_lt_zero _ h)⟩, ?_, ?_⟩
  · intro z hz
    induction z using Quotient.ind with
    | _ z =>
      obtain ⟨n, _, hzy⟩ := hz
      have heqQ : Quotient.mk hsetSetoid z = Quotient.mk hsetSetoid (hNat n) := Quotient.sound hzy
      exact heqQ ▸ hNat_isFinOrd n
  · intro z hz
    induction z using Quotient.ind with
    | _ z =>
      obtain ⟨n, _, hzy⟩ := hz
      have heqQ : Quotient.mk hsetSetoid z = Quotient.mk hsetSetoid (hNat n) := Quotient.sound hzy
      exact ⟨Quotient.mk hsetSetoid (hNat (n + 1)),
        ⟨n + 1, rfl, hEq_refl _⟩, heqQ ▸ hNat_succOf n⟩

/-! ## Section 7: Final Assembly of `OMA.solution` -/

theorem OMA.solution : type_of% @OMA.S_mo_281548.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun M x hx => finite_powerSet M x hx
  · exact fun M x => exists_rank M x
  · exact fun M x α hrank hα => finite_of_finOrd_rank M x α hrank hα
  · exact fun M hinf => exists_omega_of_infinite M hinf
  · exact fun M => kp_dichotomy M
  · refine ⟨⟨isDelta0_fFinOrd 1, isDelta0_fBij 0 1 2⟩,
      ⟨isDelta0_fOmega 1, isDelta0_fInj 0 1 4⟩,
      fun M x => ⟨finForm_iff M x, infForm_iff M x⟩⟩
  · exact fun M => exists_nat_emb M
  · refine ⟨HFModel, hfModel_all_finite, fun ⟨w, hw⟩ => omega_not_finite HFModel hw (hfModel_all_finite w)⟩
  · exact ⟨HSetModel, ⟨hOmega, hOmega_isOmega⟩, ⟨hOmega, omega_not_finite HSetModel hOmega_isOmega⟩⟩
