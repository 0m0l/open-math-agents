import OMAReductions.R_arxiv_2303_10615_R1

-- Proof of arxiv-2303.10615.R1.H1
-- Husek-Samal lower bound 2^(|V|/2 - 1) <= nu(G) for connected 3-edge-colorable
-- cubic multigraphs via Klein-coset circuit double covers and cycle-space counting.

namespace OMA.P_arxiv_2303_10615_R1_H1

open OMA.S_arxiv_2303_10615

private def EvenSub {V E : Type} [DecidableEq V] (ends : E → Sym2 V) (A : Finset E) : Prop :=
  ∀ v : V, deg ends A v = 0 ∨ deg ends A v = 2

private lemma finset_sum_le_sum {α : Type*} [DecidableEq α] {s : Finset α} {f g : α → ℕ}
    (h : ∀ x ∈ s, f x ≤ g x) : ∑ x ∈ s, f x ≤ ∑ x ∈ s, g x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact Nat.add_le_add (h a (Finset.mem_insert_self a s))
      (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

private lemma deg_le_three {V E : Type} [Fintype E] [DecidableEq V]
    {ends : E → Sym2 V} (hcub : Cubic ends) (A : Finset E) (v : V) :
    deg ends A v ≤ 3 := by
  calc deg ends A v
      ≤ deg ends Finset.univ v := Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ A))
    _ = 3 := hcub v

private lemma evenSub_iff_even_deg {V E : Type} [Fintype E] [DecidableEq V]
    {ends : E → Sym2 V} (hcub : Cubic ends) (A : Finset E) :
    EvenSub ends A ↔ ∀ v : V, Even (deg ends A v) := by
  constructor
  · intro h v
    rcases h v with h0 | h2
    · rw [h0]; exact ⟨0, rfl⟩
    · rw [h2]; exact ⟨1, rfl⟩
  · intro h v
    have hle := deg_le_three hcub A v
    obtain ⟨k, hk⟩ := h v
    omega

private lemma card_symmDiff_add_two_mul_inter {E : Type} [DecidableEq E] (X Y : Finset E) :
    (symmDiff X Y).card + 2 * (X ∩ Y).card = X.card + Y.card := by
  have hsd : symmDiff X Y = (X \ Y) ∪ (Y \ X) := rfl
  have hdisj : Disjoint (X \ Y) (Y \ X) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    exact (Finset.mem_sdiff.mp he1).2 (Finset.mem_sdiff.mp he2).1
  have h1 : (X \ Y).card + (X ∩ Y).card = X.card := Finset.card_sdiff_add_card_inter X Y
  have h2 : (Y \ X).card + (Y ∩ X).card = Y.card := Finset.card_sdiff_add_card_inter Y X
  have hcomm : (Y ∩ X).card = (X ∩ Y).card := by rw [Finset.inter_comm]
  rw [hsd, Finset.card_union_of_disjoint hdisj]
  omega

private lemma deg_symmDiff {V E : Type} [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V) (A B : Finset E) (v : V) :
    deg ends (symmDiff A B) v + 2 * deg ends (A ∩ B) v = deg ends A v + deg ends B v := by
  have hf1 : (symmDiff A B).filter (fun e => v ∈ ends e) =
      symmDiff (A.filter fun e => v ∈ ends e) (B.filter fun e => v ∈ ends e) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_symmDiff]
    tauto
  have hf2 : (A ∩ B).filter (fun e => v ∈ ends e) =
      (A.filter fun e => v ∈ ends e) ∩ (B.filter fun e => v ∈ ends e) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_inter]
    tauto
  unfold deg
  rw [hf1, hf2]
  exact card_symmDiff_add_two_mul_inter _ _

private lemma evenSub_symmDiff {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {ends : E → Sym2 V} (hcub : Cubic ends) {A B : Finset E}
    (hA : EvenSub ends A) (hB : EvenSub ends B) : EvenSub ends (symmDiff A B) := by
  rw [evenSub_iff_even_deg hcub] at hA hB ⊢
  intro v
  obtain ⟨a, ha⟩ := hA v
  obtain ⟨b, hb⟩ := hB v
  have hd := deg_symmDiff ends A B v
  refine ⟨a + b - deg ends (A ∩ B) v, ?_⟩
  omega

private lemma sym2_card_two {V : Type} [Fintype V] [DecidableEq V]
    {z : Sym2 V} (hz : ¬ z.IsDiag) :
    (Finset.univ.filter fun v : V => v ∈ z).card = 2 := by
  induction z using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := fun h => hz (h ▸ rfl)
    have hset : Finset.univ.filter (fun v : V => v ∈ s(a, b)) = {a, b} := by
      ext v; simp [Sym2.mem_iff]
    rw [hset, Finset.card_pair hab]

private lemma sum_deg_eq_two_mul_card {V E : Type} [Fintype V] [DecidableEq V]
    {ends : E → Sym2 V} (hloop : Loopless ends) (A : Finset E) :
    ∑ v : V, deg ends A v = 2 * A.card := by
  calc ∑ v : V, deg ends A v
      = ∑ e ∈ A, (Finset.univ.filter fun v : V => v ∈ ends e).card := by
          simp only [deg, Finset.card_filter]
          rw [Finset.sum_comm]
    _ = ∑ _e ∈ A, 2 := Finset.sum_congr rfl fun e _ => sym2_card_two (hloop e)
    _ = 2 * A.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

private lemma odd_deg_bdry_even_card {V E : Type} [Fintype V] [DecidableEq V]
    {ends : E → Sym2 V} (hloop : Loopless ends) (A : Finset E) :
    Even (Finset.univ.filter fun v : V => Odd (deg ends A v)).card := by
  have hsum : ∑ v : V, deg ends A v = 2 * A.card := sum_deg_eq_two_mul_card hloop A
  have hmod : (∑ v : V, deg ends A v) % 2 = 0 := by omega
  have hsum_mod : (∑ v : V, deg ends A v) % 2 =
      (∑ v : V, deg ends A v % 2) % 2 := by
    induction (Finset.univ : Finset V) using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, Nat.add_mod, ih, ← Nat.add_mod]
      omega
  have hcard : (Finset.univ.filter fun v : V => Odd (deg ends A v)).card =
      ∑ v : V, deg ends A v % 2 := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h : Odd (deg ends A v)
    · rw [if_pos h]
      obtain ⟨k, hk⟩ := h
      omega
    · rw [if_neg h]
      obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp h
      omega
  rw [Nat.even_iff, hcard]
  omega

private lemma card_evenSub_ge {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {ends : E → Sym2 V} [DecidablePred (EvenSub ends)]
    (hloop : Loopless ends) (hcub : Cubic ends) (v0 : V) :
    2 ^ (Fintype.card V / 2 + 1) ≤ (Finset.univ.filter (EvenSub ends)).card := by
  let Z1 : Finset (Finset E) := Finset.univ.filter (EvenSub ends)
  let bdry (A : Finset E) : Finset V := Finset.univ.filter fun v : V => Odd (deg ends A v)
  let bdry' (A : Finset E) : Finset V := (bdry A).erase v0
  have hbdry_eq : ∀ A B : Finset E, bdry' A = bdry' B → bdry A = bdry B := by
    intro A B h'
    have heA : Even (bdry A).card := odd_deg_bdry_even_card hloop A
    have heB : Even (bdry B).card := odd_deg_bdry_even_card hloop B
    have hmem : v0 ∈ bdry A ↔ v0 ∈ bdry B := by
      have hcA : (bdry A).card = (bdry' A).card + if v0 ∈ bdry A then 1 else 0 := by
        by_cases h : v0 ∈ bdry A
        · rw [if_pos h]; exact (Finset.card_erase_add_one h).symm
        · dsimp only [bdry']
          rw [if_neg h, Nat.add_zero, Finset.erase_eq_of_notMem h]
      have hcB : (bdry B).card = (bdry' B).card + if v0 ∈ bdry B then 1 else 0 := by
        by_cases h : v0 ∈ bdry B
        · rw [if_pos h]; exact (Finset.card_erase_add_one h).symm
        · dsimp only [bdry']
          rw [if_neg h, Nat.add_zero, Finset.erase_eq_of_notMem h]
      rw [h'] at hcA
      obtain ⟨a, ha⟩ := heA
      obtain ⟨b, hb⟩ := heB
      by_cases h1 : v0 ∈ bdry A <;> by_cases h2 : v0 ∈ bdry B
      · exact ⟨fun _ => h2, fun _ => h1⟩
      · rw [if_pos h1] at hcA; rw [if_neg h2] at hcB; omega
      · rw [if_neg h1] at hcA; rw [if_pos h2] at hcB; omega
      · exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
    ext v
    by_cases hv : v = v0
    · subst hv; exact hmem
    · have := Finset.ext_iff.mp h' v
      simp only [bdry', Finset.mem_erase, hv, ne_eq, not_false_eq_true, true_and] at this
      exact this
  have hbdry_even : ∀ A B : Finset E, bdry A = bdry B → EvenSub ends (symmDiff A B) := by
    intro A B hEq
    rw [evenSub_iff_even_deg hcub]
    intro v
    have hv := Finset.ext_iff.mp hEq v
    simp only [bdry, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    have hd := deg_symmDiff ends A B v
    by_cases hA : Odd (deg ends A v)
    · have hB : Odd (deg ends B v) := hv.mp hA
      obtain ⟨a, ha⟩ := hA
      obtain ⟨b, hb⟩ := hB
      refine ⟨a + b + 1 - deg ends (A ∩ B) v, ?_⟩
      omega
    · have hB : ¬ Odd (deg ends B v) := fun hb => hA (hv.mpr hb)
      obtain ⟨a, ha⟩ := Nat.not_odd_iff_even.mp hA
      obtain ⟨b, hb⟩ := Nat.not_odd_iff_even.mp hB
      refine ⟨a + b - deg ends (A ∩ B) v, ?_⟩
      omega
  have hfiber : ∀ Y : Finset V, (Finset.univ.filter fun A : Finset E => bdry' A = Y).card ≤ Z1.card := by
    intro Y
    by_cases hne : (Finset.univ.filter fun A : Finset E => bdry' A = Y).Nonempty
    · obtain ⟨A0, hA0⟩ := hne
      have hA0' : bdry' A0 = Y := (Finset.mem_filter.mp hA0).2
      apply Finset.card_le_card_of_injOn (fun B => symmDiff A0 B)
      · intro B hB
        have hB' : bdry' B = Y := (Finset.mem_filter.mp hB).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbdry_even A0 B (hbdry_eq A0 B (hA0'.trans hB'.symm))⟩
      · intro B1 _ B2 _ heq
        have := congrArg (symmDiff A0) heq
        simpa [symmDiff_symmDiff_cancel_left] using this
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  let P : Finset (Finset V) := (Finset.univ.erase v0).powerset
  have hmaps : ∀ A ∈ (Finset.univ : Finset (Finset E)), bdry' A ∈ P := by
    intro A _
    rw [Finset.mem_powerset]
    intro v hv
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hv).1, Finset.mem_univ v⟩
  have htot : (Finset.univ : Finset (Finset E)).card =
      ∑ Y ∈ P, (Finset.univ.filter fun A : Finset E => bdry' A = Y).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext A
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
      exact ⟨bdry' A, hmaps A (Finset.mem_univ A), rfl⟩
    · intro Y1 _ Y2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro A h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hle_prod : 2 ^ Fintype.card E ≤ P.card * Z1.card := by
    calc 2 ^ Fintype.card E
        = (Finset.univ : Finset (Finset E)).card := by
            rw [Finset.card_univ, Fintype.card_finset]
      _ = ∑ Y ∈ P, (Finset.univ.filter fun A : Finset E => bdry' A = Y).card := htot
      _ ≤ ∑ _Y ∈ P, Z1.card := finset_sum_le_sum fun Y _ => hfiber Y
      _ = P.card * Z1.card := by rw [Finset.sum_const, smul_eq_mul]
  have hPcard : P.card = 2 ^ (Fintype.card V - 1) := by
    rw [Finset.card_powerset, Finset.card_erase_of_mem (Finset.mem_univ v0), Finset.card_univ]
  have hhs : 2 * Fintype.card E = 3 * Fintype.card V := by
    have h1 := sum_deg_eq_two_mul_card hloop (Finset.univ : Finset E)
    have h2 : ∑ v : V, deg ends Finset.univ v = 3 * Fintype.card V := by
      calc ∑ v : V, deg ends Finset.univ v = ∑ _v : V, 3 := Finset.sum_congr rfl fun v _ => hcub v
        _ = 3 * Fintype.card V := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    rw [Finset.card_univ] at h1
    omega
  have hVpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v0⟩
  have hVeven : Fintype.card V % 2 = 0 := by omega
  have hEeq : Fintype.card E = (Fintype.card V - 1) + (Fintype.card V / 2 + 1) := by omega
  rw [hPcard, hEeq, pow_add] at hle_prod
  exact Nat.le_of_mul_le_mul_left hle_prod (Nat.pow_pos (by decide : 0 < 2))

private def Step {V E : Type} (ends : E → Sym2 V) (X : Finset E) (e f : E) : Prop :=
  e ∈ X ∧ f ∈ X ∧ ∃ v : V, v ∈ ends e ∧ v ∈ ends f

private def Reach {V E : Type} (ends : E → Sym2 V) (X : Finset E) (e f : E) : Prop :=
  Relation.ReflTransGen (Step ends X) e f

private lemma step_symm {V E : Type} {ends : E → Sym2 V} {X : Finset E} {e f : E}
    (h : Step ends X e f) : Step ends X f e :=
  ⟨h.2.1, h.1, let ⟨v, hv1, hv2⟩ := h.2.2; ⟨v, hv2, hv1⟩⟩

private lemma reach_symm {V E : Type} {ends : E → Sym2 V} {X : Finset E} {e f : E}
    (h : Reach ends X e f) : Reach ends X f e := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (step_symm hstep) ih

private lemma reach_in_comp {V E : Type} {ends : E → Sym2 V} {X : Finset E} {e0 f g : E}
    [DecidablePred (Reach ends X e0)]
    (hf : Reach ends X e0 f) (hfg : Reach ends X f g) :
    Relation.ReflTransGen (Step ends (X.filter (Reach ends X e0))) f g := by
  induction hfg with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hfb hbc ih =>
    have hb : Reach ends X e0 b := hf.trans hfb
    have hc : Reach ends X e0 c := hb.trans (Relation.ReflTransGen.single hbc)
    exact ih.tail ⟨Finset.mem_filter.mpr ⟨hbc.1, hb⟩, Finset.mem_filter.mpr ⟨hbc.2.1, hc⟩, hbc.2.2⟩

private noncomputable def circuits {V E : Type} [DecidableEq E]
    (ends : E → Sym2 V) (X : Finset E) : Finset (Finset E) := by
  classical
  exact X.image fun e => X.filter (Reach ends X e)

private lemma comp_isCircuit {V E : Type} [DecidableEq V]
    {ends : E → Sym2 V} {X : Finset E} (hX : EvenSub ends X)
    {e : E} (he : e ∈ X) :
    IsCircuit ends (by classical exact X.filter (Reach ends X e)) := by
  classical
  let K := X.filter (Reach ends X e)
  refine ⟨⟨e, Finset.mem_filter.mpr ⟨he, Relation.ReflTransGen.refl⟩⟩, ?_, ?_⟩
  · intro v
    by_cases hv : ∃ f ∈ K, v ∈ ends f
    · right
      obtain ⟨f, hfK, hvf⟩ := hv
      have hfeq : K.filter (fun g => v ∈ ends g) = X.filter (fun g => v ∈ ends g) := by
        ext g
        simp only [Finset.mem_filter, K]
        constructor
        · rintro ⟨⟨hgX, _⟩, hvg⟩; exact ⟨hgX, hvg⟩
        · rintro ⟨hgX, hvg⟩
          have hfX : f ∈ X := (Finset.mem_filter.mp hfK).1
          have hef : Reach ends X e f := (Finset.mem_filter.mp hfK).2
          exact ⟨⟨hgX, hef.trans (Relation.ReflTransGen.single ⟨hfX, hgX, v, hvf, hvg⟩)⟩, hvg⟩
      have hfX : f ∈ X := (Finset.mem_filter.mp hfK).1
      have hpos : 0 < deg ends X v := Finset.card_pos.mpr ⟨f, Finset.mem_filter.mpr ⟨hfX, hvf⟩⟩
      unfold deg
      rw [hfeq]
      rcases hX v with h0 | h2
      · rw [h0] at hpos; omega
      · exact h2
    · left
      unfold deg
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro f hfK hvf
      exact hv ⟨f, hfK, hvf⟩
  · intro f hf g hg
    have hef : Reach ends X e f := (Finset.mem_filter.mp hf).2
    have heg : Reach ends X e g := (Finset.mem_filter.mp hg).2
    exact reach_in_comp hef ((reach_symm hef).trans heg)

private lemma mem_circuits_isCircuit {V E : Type} [DecidableEq V] [DecidableEq E]
    {ends : E → Sym2 V} {X : Finset E} (hX : EvenSub ends X)
    {K : Finset E} (hK : K ∈ circuits ends X) : IsCircuit ends K := by
  classical
  simp only [circuits, Finset.mem_image] at hK
  obtain ⟨e, he, rfl⟩ := hK
  exact comp_isCircuit hX he

private lemma mem_circuits_subset {V E : Type} [DecidableEq E]
    {ends : E → Sym2 V} {X K : Finset E}
    (hK : K ∈ circuits ends X) : K ⊆ X := by
  classical
  simp only [circuits, Finset.mem_image] at hK
  obtain ⟨e, _, rfl⟩ := hK
  exact Finset.filter_subset _ _

private lemma circuits_filter_card {V E : Type} [DecidableEq E]
    (ends : E → Sym2 V) (X : Finset E) (e : E) :
    ((circuits ends X).filter fun K => e ∈ K).card = if e ∈ X then 1 else 0 := by
  classical
  by_cases he : e ∈ X
  · rw [if_pos he]
    have hset : (circuits ends X).filter (fun K => e ∈ K) = {X.filter (Reach ends X e)} := by
      ext K
      simp only [Finset.mem_filter, Finset.mem_singleton, circuits, Finset.mem_image]
      constructor
      · rintro ⟨⟨f, hfX, rfl⟩, heK⟩
        have hfe : Reach ends X f e := (Finset.mem_filter.mp heK).2
        ext g
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨hgX, hfg⟩ => ⟨hgX, (reach_symm hfe).trans hfg⟩,
               fun ⟨hgX, heg⟩ => ⟨hgX, hfe.trans heg⟩⟩
      · rintro rfl
        exact ⟨⟨e, he, rfl⟩, Finset.mem_filter.mpr ⟨he, Relation.ReflTransGen.refl⟩⟩
    rw [hset, Finset.card_singleton]
  · rw [if_neg he, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro K hK heK
    exact he (mem_circuits_subset hK heK)

private def colorClass {E : Type} [Fintype E] (c : E → Fin 3) : Fin 4 → Finset E
  | ⟨0, _⟩ => ∅
  | ⟨1, _⟩ => Finset.univ.filter fun e => c e ≠ 0
  | ⟨2, _⟩ => Finset.univ.filter fun e => c e ≠ 1
  | ⟨3, _⟩ => Finset.univ.filter fun e => c e ≠ 2

private lemma color_surj_at {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {ends : E → Sym2 V} (hcub : Cubic ends) (c : E → Fin 3)
    (hc : ∀ e f : E, e ≠ f → (∃ v : V, v ∈ ends e ∧ v ∈ ends f) → c e ≠ c f)
    (v : V) (m : Fin 3) :
    ∃ e : E, v ∈ ends e ∧ c e = m := by
  let Iv : Finset E := Finset.univ.filter fun e => v ∈ ends e
  have hcard : Iv.card = 3 := hcub v
  have hinj : Set.InjOn c (Iv : Set E) := by
    intro e he f hf hce
    by_contra hne
    exact hc e f hne ⟨v, (Finset.mem_filter.mp he).2, (Finset.mem_filter.mp hf).2⟩ hce
  have himg_card : (Iv.image c).card = 3 := by
    rw [Finset.card_image_of_injOn hinj, hcard]
  have himg_univ : Iv.image c = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [himg_card, Fintype.card_fin])
  have hm : m ∈ Iv.image c := himg_univ ▸ Finset.mem_univ m
  obtain ⟨e, heIv, hce⟩ := Finset.mem_image.mp hm
  exact ⟨e, (Finset.mem_filter.mp heIv).2, hce⟩

private lemma colorClass_evenSub {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {ends : E → Sym2 V} (hcub : Cubic ends) (c : E → Fin 3)
    (hc : ∀ e f : E, e ≠ f → (∃ v : V, v ∈ ends e ∧ v ∈ ends f) → c e ≠ c f)
    (k : Fin 4) : EvenSub ends (colorClass c k) := by
  intro v
  have haux : ∀ m : Fin 3, ((Finset.univ.filter fun e => c e ≠ m).filter fun e => v ∈ ends e).card = 2 := by
    intro m
    obtain ⟨em, hvem, hcem⟩ := color_surj_at hcub c hc v m
    have hset : ((Finset.univ.filter fun e => c e ≠ m).filter fun e => v ∈ ends e) =
        (Finset.univ.filter fun e => v ∈ ends e).erase em := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · rintro ⟨hne, hve⟩
        exact ⟨fun heq => hne (heq ▸ hcem), hve⟩
      · rintro ⟨hne, hve⟩
        exact ⟨fun hce => hc e em hne ⟨v, hve, hvem⟩ (hce.trans hcem.symm), hve⟩
    have hvem_mem : em ∈ (Finset.univ.filter fun e : E => v ∈ ends e) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvem⟩
    rw [hset, Finset.card_erase_of_mem hvem_mem]
    have h3 := hcub v
    unfold deg at h3
    omega
  fin_cases k
  · left; simp [colorClass, deg]
  · right; exact haux 0
  · right; exact haux 1
  · right; exact haux 2

private lemma mem_colorClass_iff {E : Type} [Fintype E] (c : E → Fin 3) (e : E) (k : Fin 4) :
    e ∈ colorClass c k ↔
      match k with
      | ⟨0, _⟩ => False
      | ⟨1, _⟩ => c e ≠ 0
      | ⟨2, _⟩ => c e ≠ 1
      | ⟨3, _⟩ => c e ≠ 2 := by
  fin_cases k <;> simp [colorClass]

private lemma mem_colorClass_succ {E : Type} [Fintype E] (c : E → Fin 3) (m : Fin 3) (e : E) :
    e ∈ colorClass c ⟨m.val + 1, by omega⟩ ↔ c e ≠ m := by
  fin_cases m <;> simp [colorClass]

private lemma sum_mem_symmDiff_colorClass {E : Type} [Fintype E] [DecidableEq E]
    (c : E → Fin 3) (A : Finset E) (e : E) :
    (if e ∈ symmDiff A (colorClass c 0) then 1 else 0) +
    (if e ∈ symmDiff A (colorClass c 1) then 1 else 0) +
    (if e ∈ symmDiff A (colorClass c 2) then 1 else 0) +
    (if e ∈ symmDiff A (colorClass c 3) then 1 else 0) = 2 := by
  simp only [Finset.mem_symmDiff, mem_colorClass_iff]
  generalize hce : c e = m
  by_cases hA : e ∈ A <;> fin_cases m <;> simp [hA]

private lemma fin4_color_uniq :
    ∀ (k1 k2 : Fin 4) (m1 m2 : Fin 3), m1 ≠ m2 →
      ((k1.val ≠ 0 ∧ m1.val + 1 ≠ k1.val) ↔ (k2.val ≠ 0 ∧ m1.val + 1 ≠ k2.val)) →
      ((k1.val ≠ 0 ∧ m2.val + 1 ≠ k1.val) ↔ (k2.val ≠ 0 ∧ m2.val + 1 ≠ k2.val)) →
      k1 = k2 := by
  decide

private lemma mem_colorClass_val_iff {E : Type} [Fintype E] (c : E → Fin 3) (e : E) (k : Fin 4) :
    e ∈ colorClass c k ↔ k.val ≠ 0 ∧ (c e).val + 1 ≠ k.val := by
  rw [mem_colorClass_iff]
  fin_cases k
  · simp
  · change c e ≠ 0 ↔ 1 ≠ 0 ∧ (c e).val + 1 ≠ 1
    exact ⟨fun h => ⟨by decide, fun h0 => h (Fin.ext (by omega))⟩, fun h h0 => h.2 (by simp [h0])⟩
  · change c e ≠ 1 ↔ 2 ≠ 0 ∧ (c e).val + 1 ≠ 2
    exact ⟨fun h => ⟨by decide, fun h0 => h (Fin.ext (by omega))⟩, fun h h0 => h.2 (by simp [h0])⟩
  · change c e ≠ 2 ↔ 3 ≠ 0 ∧ (c e).val + 1 ≠ 3
    exact ⟨fun h => ⟨by decide, fun h0 => h (Fin.ext (by omega))⟩, fun h h0 => h.2 (by simp [h0])⟩

private lemma colorClass_unique_of_two {E : Type} [Fintype E]
    {c : E → Fin 3} {e g : E} (hcg : c e ≠ c g)
    {k1 k2 : Fin 4}
    (he : (e ∈ colorClass c k1) ↔ (e ∈ colorClass c k2))
    (hg : (g ∈ colorClass c k1) ↔ (g ∈ colorClass c k2)) : k1 = k2 :=
  fin4_color_uniq k1 k2 (c e) (c g) hcg
    (by simpa only [mem_colorClass_val_iff] using he)
    (by simpa only [mem_colorClass_val_iff] using hg)

private lemma exists_zero_deg_coset {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {ends : E → Sym2 V} (hcub : Cubic ends) (c : E → Fin 3)
    (hc : ∀ e f : E, e ≠ f → (∃ v : V, v ∈ ends e ∧ v ∈ ends f) → c e ≠ c f)
    (v0 : V) {A : Finset E} (hA : EvenSub ends A) :
    ∃ k : Fin 4, deg ends (symmDiff A (colorClass c k)) v0 = 0 := by
  rcases hA v0 with h0 | h2
  · refine ⟨0, ?_⟩
    have hsd : symmDiff A (colorClass c 0) = A := by
      ext e; simp [Finset.mem_symmDiff, colorClass]
    rw [hsd]
    exact h0
  · have hsub : A.filter (fun e => v0 ∈ ends e) ⊂ Finset.univ.filter (fun e => v0 ∈ ends e) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset_filter _ (Finset.subset_univ _), ?_⟩
      intro heq
      have := congrArg Finset.card heq
      have h3 := hcub v0
      unfold deg at h2 h3
      omega
    obtain ⟨em, hm_univ, hm_notA⟩ := Finset.exists_of_ssubset hsub
    have hvem : v0 ∈ ends em := (Finset.mem_filter.mp hm_univ).2
    have hemA : em ∉ A := fun h => hm_notA (Finset.mem_filter.mpr ⟨h, hvem⟩)
    let m : Fin 3 := c em
    let k : Fin 4 := ⟨m.val + 1, by omega⟩
    refine ⟨k, ?_⟩
    have hmatch : ∀ e : E, v0 ∈ ends e → (e ∈ A ↔ e ∈ colorClass c k) := by
      intro e hve
      have hce : c e ≠ m ↔ e ≠ em := by
        constructor
        · intro hne heq; exact hne (heq ▸ rfl)
        · intro hne; exact hc e em hne ⟨v0, hve, hvem⟩
      have hck : e ∈ colorClass c k ↔ c e ≠ m := mem_colorClass_succ c m e
      rw [hck, hce]
      have hAeq : A.filter (fun x => v0 ∈ ends x) = (Finset.univ.filter fun x => v0 ∈ ends x).erase em := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          have hxA := (Finset.mem_filter.mp hx).1
          have hxv := (Finset.mem_filter.mp hx).2
          exact Finset.mem_erase.mpr ⟨fun heq => hemA (heq ▸ hxA), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxv⟩⟩
        · rw [Finset.card_erase_of_mem hm_univ]
          have h3 := hcub v0
          unfold deg at h2 h3
          omega
      have hx := Finset.ext_iff.mp hAeq e
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, hve, and_true] at hx
      exact hx
    unfold deg
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e hesd hve
    have := hmatch e hve
    simp only [Finset.mem_symmDiff] at hesd
    tauto

private noncomputable def phiCDC {V E : Type} [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V) (c : E → Fin 3) (A : Finset E) :
    Multiset (Finset E) :=
  (circuits ends (symmDiff A (colorClass c 0))).val +
  (circuits ends (symmDiff A (colorClass c 1))).val +
  (circuits ends (symmDiff A (colorClass c 2))).val +
  (circuits ends (symmDiff A (colorClass c 3))).val

private lemma phiCDC_isCDC {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {ends : E → Sym2 V} (hcub : Cubic ends) (c : E → Fin 3)
    (hc : ∀ e f : E, e ≠ f → (∃ v : V, v ∈ ends e ∧ v ∈ ends f) → c e ≠ c f)
    {A : Finset E} (hA : EvenSub ends A) :
    IsCDC ends (phiCDC ends c A) := by
  have hEk : ∀ k : Fin 4, EvenSub ends (symmDiff A (colorClass c k)) :=
    fun k => evenSub_symmDiff hcub hA (colorClass_evenSub hcub c hc k)
  refine ⟨?_, ?_⟩
  · intro K hK
    simp only [phiCDC, Multiset.mem_add, Finset.mem_val] at hK
    rcases hK with ((h | h) | h) | h
    · exact mem_circuits_isCircuit (hEk 0) h
    · exact mem_circuits_isCircuit (hEk 1) h
    · exact mem_circuits_isCircuit (hEk 2) h
    · exact mem_circuits_isCircuit (hEk 3) h
  · intro e
    simp only [phiCDC, Multiset.filter_add, Multiset.card_add]
    have hval : ∀ X : Finset E, (Multiset.filter (fun K => e ∈ K) (circuits ends X).val).card =
        ((circuits ends X).filter fun K => e ∈ K).card := fun _ => rfl
    rw [hval, hval, hval, hval, circuits_filter_card, circuits_filter_card,
      circuits_filter_card, circuits_filter_card]
    exact sum_mem_symmDiff_colorClass c A e

private lemma phiCDC_injOn {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {ends : E → Sym2 V} (hcub : Cubic ends) (hconn : ConnectedWithout ends ∅)
    (c : E → Fin 3)
    (hc : ∀ e f : E, e ≠ f → (∃ v : V, v ∈ ends e ∧ v ∈ ends f) → c e ≠ c f)
    (v0 : V) :
    Set.InjOn (phiCDC ends c)
      ({A : Finset E | EvenSub ends A ∧ deg ends A v0 = 0} : Set (Finset E)) := by
  classical
  intro A hA B hB hphi
  obtain ⟨hAe, hA0⟩ := hA
  obtain ⟨hBe, hB0⟩ := hB
  let Agree (v : V) : Prop := ∀ e : E, v ∈ ends e → (e ∈ A ↔ e ∈ B)
  have hAgree0 : Agree v0 := by
    intro e hve
    have h1 : e ∉ A := by
      intro heA
      have hpos : 0 < deg ends A v0 := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heA, hve⟩⟩
      omega
    have h2 : e ∉ B := by
      intro heB
      have hpos : 0 < deg ends B v0 := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heB, hve⟩⟩
      omega
    exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
  have hstep : ∀ u w : V, Agree u → (∃ e : E, e ∉ (∅ : Set E) ∧ ends e = s(u, w)) → Agree w := by
    rintro u w hAu ⟨e, _, heuw⟩
    have hue : u ∈ ends e := by rw [heuw]; simp
    have hwe : w ∈ ends e := by rw [heuw]; simp
    have hex_k : ∃ k1 : Fin 4, e ∈ symmDiff A (colorClass c k1) := by
      have hsum := sum_mem_symmDiff_colorClass c A e
      by_cases h0 : e ∈ symmDiff A (colorClass c 0)
      · exact ⟨0, h0⟩
      · by_cases h1 : e ∈ symmDiff A (colorClass c 1)
        · exact ⟨1, h1⟩
        · by_cases h2 : e ∈ symmDiff A (colorClass c 2)
          · exact ⟨2, h2⟩
          · by_cases h3 : e ∈ symmDiff A (colorClass c 3)
            · exact ⟨3, h3⟩
            · simp [h0, h1, h2, h3] at hsum
    obtain ⟨k1, heAk1⟩ := hex_k
    let Ak1 := symmDiff A (colorClass c k1)
    have hEAk1 : EvenSub ends Ak1 := evenSub_symmDiff hcub hAe (colorClass_evenSub hcub c hc k1)
    have hdeg_u : deg ends Ak1 u = 2 := by
      have hpos : 0 < deg ends Ak1 u := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heAk1, hue⟩⟩
      rcases hEAk1 u with h0 | h2
      · omega
      · exact h2
    have hex_g : ∃ g1 ∈ Ak1, g1 ≠ e ∧ u ∈ ends g1 := by
      have hgt : 1 < (Ak1.filter fun x => u ∈ ends x).card := by unfold deg at hdeg_u; omega
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hgt
      by_cases hxe : x = e
      · exact ⟨y, (Finset.mem_filter.mp hy).1, hxe ▸ hxy.symm, (Finset.mem_filter.mp hy).2⟩
      · exact ⟨x, (Finset.mem_filter.mp hx).1, hxe, (Finset.mem_filter.mp hx).2⟩
    obtain ⟨g1, hg1Ak1, hg1ne, hug1⟩ := hex_g
    let K : Finset E := Ak1.filter (Reach ends Ak1 e)
    have hK_in_A : K ∈ circuits ends Ak1 := Finset.mem_image.mpr ⟨e, heAk1, rfl⟩
    have heK : e ∈ K := Finset.mem_filter.mpr ⟨heAk1, Relation.ReflTransGen.refl⟩
    have hg1K : g1 ∈ K := Finset.mem_filter.mpr
      ⟨hg1Ak1, Relation.ReflTransGen.single ⟨heAk1, hg1Ak1, u, hue, hug1⟩⟩
    have hK_phiA : K ∈ phiCDC ends c A := by
      fin_cases k1 <;> simp only [phiCDC, Multiset.mem_add, Finset.mem_val]
      · exact Or.inl (Or.inl (Or.inl hK_in_A))
      · exact Or.inl (Or.inl (Or.inr hK_in_A))
      · exact Or.inl (Or.inr hK_in_A)
      · exact Or.inr hK_in_A
    have hK_phiB : K ∈ phiCDC ends c B := hphi ▸ hK_phiA
    have hex_j : ∃ j : Fin 4, K ∈ circuits ends (symmDiff B (colorClass c j)) := by
      simp only [phiCDC, Multiset.mem_add, Finset.mem_val] at hK_phiB
      rcases hK_phiB with ((h | h) | h) | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
      · exact ⟨3, h⟩
    obtain ⟨j, hK_Bj⟩ := hex_j
    have hK_sub_Bj : K ⊆ symmDiff B (colorClass c j) := mem_circuits_subset hK_Bj
    have heBj : e ∈ symmDiff B (colorClass c j) := hK_sub_Bj heK
    have hg1Bj : g1 ∈ symmDiff B (colorClass c j) := hK_sub_Bj hg1K
    have hjk : k1 = j := by
      apply colorClass_unique_of_two (hc e g1 hg1ne.symm ⟨u, hue, hug1⟩)
      · have hABe := hAu e hue
        simp only [Finset.mem_symmDiff] at heAk1 heBj
        tauto
      · have hABg := hAu g1 hug1
        simp only [Ak1, Finset.mem_symmDiff] at hg1Ak1 hg1Bj
        tauto
    subst hjk
    let Bk1 := symmDiff B (colorClass c k1)
    have hEBk1 : EvenSub ends Bk1 := evenSub_symmDiff hcub hBe (colorClass_evenSub hcub c hc k1)
    have hK_circ : IsCircuit ends K := comp_isCircuit hEAk1 heAk1
    have hK_deg_w : deg ends K w = 2 := by
      have hpos : 0 < deg ends K w := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heK, hwe⟩⟩
      rcases hK_circ.2.1 w with h0 | h2
      · omega
      · exact h2
    have hK_sub_Ak1 : K ⊆ Ak1 := Finset.filter_subset _ _
    have hAk1_deg_w : deg ends Ak1 w = 2 := by
      have hpos : 0 < deg ends Ak1 w := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heAk1, hwe⟩⟩
      rcases hEAk1 w with h0 | h2 <;> omega
    have hBk1_deg_w : deg ends Bk1 w = 2 := by
      have hpos : 0 < deg ends Bk1 w := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨hK_sub_Bj heK, hwe⟩⟩
      rcases hEBk1 w with h0 | h2 <;> omega
    have hEqA : K.filter (fun f => w ∈ ends f) = Ak1.filter (fun f => w ∈ ends f) :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset_filter _ hK_sub_Ak1) (by unfold deg at hK_deg_w hAk1_deg_w; omega)
    have hEqB : K.filter (fun f => w ∈ ends f) = Bk1.filter (fun f => w ∈ ends f) :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset_filter _ hK_sub_Bj) (by unfold deg at hK_deg_w hBk1_deg_w; omega)
    intro f hwf
    have hABf : f ∈ Ak1 ↔ f ∈ Bk1 := by
      have h1 := Finset.ext_iff.mp (hEqA.symm.trans hEqB) f
      simp only [Finset.mem_filter, hwf, and_true] at h1
      exact h1
    simp only [Ak1, Bk1, Finset.mem_symmDiff] at hABf
    tauto
  have hAgreeAll : ∀ v : V, Agree v := by
    intro v
    have hpath := hconn v0 v
    induction hpath with
    | refl => exact hAgree0
    | tail _ he ih => exact hstep _ _ ih he
  ext e
  induction he : ends e using Sym2.ind with
  | _ a b =>
    exact hAgreeAll a e (by rw [he]; simp)

private lemma isCDC_finite_local {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V) :
    {C : Multiset (Finset E) | IsCDC ends C}.Finite := by
  let U : Multiset (Finset E) := (Finset.univ : Finset (Finset E)).val +
    (Finset.univ : Finset (Finset E)).val
  refine (U.powerset.toFinset.finite_toSet).subset ?_
  intro C hC
  rw [Finset.mem_coe, Multiset.mem_toFinset, Multiset.mem_powerset, Multiset.le_iff_count]
  intro S
  by_cases hS : S ∈ C
  · obtain ⟨e, he⟩ := (hC.1 S hS).1
    have hcnt : C.count S ≤ (C.filter fun T => e ∈ T).card := by
      have h1 : C.count S ≤ (C.filter fun T => e ∈ T).count S := by
        rw [Multiset.count_filter]; simp [he]
      exact h1.trans (Multiset.count_le_card _ _)
    have h2 : (C.filter fun T => e ∈ T).card = 2 := hC.2 e
    have hU1 : (Finset.univ : Finset (Finset E)).val.count S = 1 :=
      Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ S)
    have hU : U.count S = 2 := by simp [U, Multiset.count_add, hU1]
    omega
  · simp [Multiset.count_eq_zero.mpr hS]

theorem main : OMA.R_arxiv_2303_10615_R1.H1 := by
  classical
  intro V E _ _ _ _ ends hV4 hloop hcub hconn _hbridge ⟨c, hc⟩
  have hVpos : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v0⟩ := hVpos
  let Z1 : Finset (Finset E) := Finset.univ.filter (EvenSub ends)
  let Z10 : Finset (Finset E) := Z1.filter fun A => deg ends A v0 = 0
  have hZ1_le : Z1.card ≤ 4 * Z10.card := by
    have hcov : Z1 ⊆ Z10.biUnion fun A => Finset.univ.image fun k : Fin 4 => symmDiff A (colorClass c k) := by
      intro B hB
      have hBe : EvenSub ends B := (Finset.mem_filter.mp hB).2
      obtain ⟨k, hk⟩ := exists_zero_deg_coset hcub c hc v0 hBe
      let A := symmDiff B (colorClass c k)
      have hAe : EvenSub ends A := evenSub_symmDiff hcub hBe (colorClass_evenSub hcub c hc k)
      refine Finset.mem_biUnion.mpr ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAe⟩, hk⟩, ?_⟩
      refine Finset.mem_image.mpr ⟨k, Finset.mem_univ k, ?_⟩
      simp [A]
    calc Z1.card
        ≤ (Z10.biUnion fun A => Finset.univ.image fun k : Fin 4 => symmDiff A (colorClass c k)).card :=
            Finset.card_le_card hcov
      _ ≤ ∑ A ∈ Z10, (Finset.univ.image fun k : Fin 4 => symmDiff A (colorClass c k)).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _A ∈ Z10, 4 := finset_sum_le_sum fun A _ =>
            (Finset.card_image_le).trans (by simp)
      _ = 4 * Z10.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hZ1_ge : 2 ^ (Fintype.card V / 2 + 1) ≤ Z1.card := card_evenSub_ge hloop hcub v0
  have hZ10_ge : 2 ^ (Fintype.card V / 2 - 1) ≤ Z10.card := by
    have hpow : 2 ^ (Fintype.card V / 2 + 1) = 4 * 2 ^ (Fintype.card V / 2 - 1) := by
      have h2 : Fintype.card V / 2 + 1 = (Fintype.card V / 2 - 1) + 2 := by omega
      rw [h2, pow_add]
      ring
    omega
  have hsub : (phiCDC ends c) '' (Z10 : Set (Finset E)) ⊆ {C : Multiset (Finset E) | IsCDC ends C} := by
    rintro C ⟨A, hA, rfl⟩
    have hAe : EvenSub ends A := (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).2
    exact phiCDC_isCDC hcub c hc hAe
  have hinj : Set.InjOn (phiCDC ends c) (Z10 : Set (Finset E)) := by
    intro A hA B hB hEq
    have hA' : EvenSub ends A ∧ deg ends A v0 = 0 :=
      ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).2, (Finset.mem_filter.mp hA).2⟩
    have hB' : EvenSub ends B ∧ deg ends B v0 = 0 :=
      ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).2, (Finset.mem_filter.mp hB).2⟩
    exact phiCDC_injOn hcub hconn c hc v0 hA' hB' hEq
  calc 2 ^ (Fintype.card V / 2 - 1)
      ≤ Z10.card := hZ10_ge
    _ = (Z10 : Set (Finset E)).ncard := (Set.ncard_coe_finset Z10).symm
    _ = ((phiCDC ends c) '' (Z10 : Set (Finset E))).ncard :=
          (hinj.ncard_image).symm
    _ ≤ {C : Multiset (Finset E) | IsCDC ends C}.ncard :=
          Set.ncard_le_ncard hsub (isCDC_finite_local ends)

end OMA.P_arxiv_2303_10615_R1_H1

theorem OMA.solution : OMA.R_arxiv_2303_10615_R1.H1 :=
  OMA.P_arxiv_2303_10615_R1_H1.main
