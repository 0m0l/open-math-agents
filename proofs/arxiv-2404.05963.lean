import OMAStatements.S_arxiv_2404_05963
import Mathlib

/-!
# Counting missing incidences between two consecutive layers

Becker, Cameron, Hanely, Ong and Previte, arXiv:2404.05963, Corollary 6.
This shortening keeps the off-middle LYM reduction from @marcusbuffett (PR #55825).
For the middle layers the argument below counts missing flags directly, including
a quantitative deficit. It uses a minimum-degree neighborhood in place of the
case split in the paper. Individual adaptations from the Wiki are marked below.
-/

namespace OMA.FortFlags
open Finset OMA.S_arxiv_2404_05963
open scoped Classical
noncomputable section
variable {n k : ℕ} {G : SimpleGraph (Fin n)}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/db00a0d20f97bd3e1ab8f5e0fefcdbd1bfad8c23/proofs/arxiv-2404.05963.lean#L34-L47 (via LTS Wiki)
theorem twins_fort {a b : Fin n} (hab : a ≠ b)
    (h : ∀ x, x ≠ a → x ≠ b → (G.Adj x a ↔ G.Adj x b)) : IsFort G {a, b} := by
  refine ⟨⟨a, by simp⟩, fun x hx => ?_⟩
  simp only [mem_insert, mem_singleton, not_or] at hx
  have hiff := h x hx.1 hx.2
  rintro ⟨u, ⟨hu, hxu⟩, huniq⟩
  simp only [mem_insert, mem_singleton] at hu
  rcases hu with hu | hu
  · rw [hu] at hxu
    have := huniq b ⟨by simp, hiff.1 hxu⟩
    exact hab (this.trans hu).symm
  · rw [hu] at hxu
    have := huniq a ⟨by simp, hiff.2 hxu⟩
    exact hab (this.trans hu)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/db00a0d20f97bd3e1ab8f5e0fefcdbd1bfad8c23/proofs/arxiv-2404.05963.lean#L49-L59 (via LTS Wiki)
theorem exists_minimal : ∀ F : Finset (Fin n), IsFort G F → ∃ F' ⊆ F, IsMinimalFort G F' := by
  intro F
  induction F using Finset.strongInduction with
  | H F ih =>
    intro hF
    by_cases hmin : ∀ F', F' ⊂ F → ¬ IsFort G F'
    · exact ⟨F, subset_rfl, hF, hmin⟩
    · push Not at hmin
      obtain ⟨F', hlt, hF'⟩ := hmin
      obtain ⟨F'', hsub, hm⟩ := ih F' hlt hF'
      exact ⟨F'', hsub.trans hlt.subset, hm⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/db00a0d20f97bd3e1ab8f5e0fefcdbd1bfad8c23/proofs/arxiv-2404.05963.lean#L241-L259 (via LTS Wiki)
theorem choose_lt_middle {s : ℕ} (hs : s ≤ n) (h1 : s ≠ n / 2) (h2 : s ≠ n - n / 2) :
    n.choose s < n.choose (n / 2) := by
  have key : ∀ r, r < n / 2 → n.choose r < n.choose (n / 2) := by
    intro r hr
    have he := Nat.choose_succ_right_eq n r
    have hp := Nat.mul_lt_mul_of_pos_left (show r + 1 < n-r by omega)
      (Nat.choose_pos (show r ≤ n by omega))
    exact lt_of_lt_of_le (Nat.lt_of_mul_lt_mul_right (by rw [← he] at hp; exact hp))
      (Nat.choose_le_middle (r+1) n)
  rcases lt_or_gt_of_ne h1 with h | h
  · exact key s h
  · rw [← Nat.choose_symm hs]
    exact key (n - s) (by omega)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/db00a0d20f97bd3e1ab8f5e0fefcdbd1bfad8c23/proofs/arxiv-2404.05963.lean#L261-L262 (via LTS Wiki)
theorem card_le_n (F : Finset (Fin n)) : F.card ≤ n := by
  simpa using card_le_univ F

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/db00a0d20f97bd3e1ab8f5e0fefcdbd1bfad8c23/proofs/arxiv-2404.05963.lean#L265-L283 (via LTS Wiki)
theorem card_lt_of_small {M : Finset (Finset (Fin n))}
    (hM : IsAntichain (· ⊆ ·) (M : Set (Finset (Fin n)))) {F : Finset (Fin n)} (hF : F ∈ M)
    (hlt : n.choose F.card < n.choose (n / 2)) : M.card < n.choose (n / 2) := by
  have hlym := Finset.lubell_yamamoto_meshalkin_inequality_sum_inv_choose (𝕜 := ℚ) hM
  simp only [Fintype.card_fin] at hlym
  have hpos : (0 : ℚ) < n.choose (n / 2) := by
    exact_mod_cast Nat.choose_pos (Nat.div_le_self _ _)
  have hsum : ∑ _s ∈ M, ((n.choose (n / 2) : ℚ))⁻¹ < ∑ s ∈ M, ((n.choose s.card : ℚ))⁻¹ := by
    apply Finset.sum_lt_sum
    · intro s _
      apply inv_anti₀
      · exact_mod_cast Nat.choose_pos (card_le_n s)
      · exact_mod_cast Nat.choose_le_middle _ _
    · refine ⟨F, hF, inv_strictAnti₀ ?_ (by exact_mod_cast hlt)⟩
      exact_mod_cast Nat.choose_pos (card_le_n F)
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have h2 : (M.card : ℚ) * (n.choose (n / 2) : ℚ)⁻¹ < 1 := lt_of_lt_of_le hsum hlym
  rw [mul_inv_lt_iff₀ hpos, one_mul] at h2
  exact_mod_cast h2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/db00a0d20f97bd3e1ab8f5e0fefcdbd1bfad8c23/proofs/arxiv-2404.05963.lean#L440-L445 (via LTS Wiki)
theorem antichain (G : SimpleGraph (Fin n)) [DecidablePred (IsMinimalFort G)] :
    IsAntichain (· ⊆ ·)
      (((univ : Finset (Finset (Fin n))).filter (IsMinimalFort G)) : Set (Finset (Fin n))) := by
  intro F1 h1 F2 h2 hne hsub
  simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at h1 h2
  exact h2.2 F1 (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne⟩) h1.1

def pairs {α : Type} (S : Finset α) (f : α → Finset (Fin n)) :=
  (S ×ˢ univ).filter (fun p => p.2 ∈ f p.1)

@[simp] theorem pair_mem {α : Type} {S : Finset α} {f : α → Finset (Fin n)} {x i} :
    (x,i) ∈ pairs S f ↔ x ∈ S ∧ i ∈ f x := by simp [pairs]

-- Adapted from @SudharsanAnimations.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/db00a0d20f97bd3e1ab8f5e0fefcdbd1bfad8c23/proofs/oeis-a293821.lean#L188-L191 (via LTS Wiki)
theorem pair_count {α : Type} (S : Finset α) (f : α → Finset (Fin n)) :
    (pairs S f).card = ∑ x ∈ S, (f x).card := by
  rw [pairs, card_filter, sum_product]
  simp

def flags (n k : ℕ) := pairs (powersetCard k (univ : Finset (Fin n))) (·ᶜ)

def holes (G : SimpleGraph (Fin n)) (k : ℕ) :=
  (flags n k).filter (fun p => ¬ IsMinimalFort G p.1 ∧ ¬ IsMinimalFort G (insert p.2 p.1))

theorem hole {F : Finset (Fin n)} {i : Fin n} (hs : F.card = k) (hi : i ∉ F)
    (hF : ¬ IsFort G F) (hFi : ¬ IsMinimalFort G (insert i F)) : (F,i) ∈ holes G k := by
  simpa [holes, flags, hs, hi, hFi] using (fun h : IsMinimalFort G F => hF h.1)

theorem budget {M : Finset (Finset (Fin n))} (hm : ∀ F ∈ M, IsMinimalFort G F)
    (ha : IsAntichain (· ⊆ ·) (M : Set (Finset (Fin n))))
    (hs : ∀ F ∈ M, F.card = k ∨ F.card = k+1) (hn : n ≤ 2*k+1) :
    M.card * (n-k) + (holes G k).card ≤ n.choose k * (n-k) := by
  let f (F : Finset (Fin n)) := if F.card = k then Fᶜ else F
  have total : (flags n k).card = n.choose k * (n-k) := by
    rw [flags, pair_count]
    convert sum_congr (s₁ := powersetCard k (univ : Finset (Fin n))) rfl
      (g := fun _ => n-k) (fun F hF => ?_) using 1
    · simp
    · simp [card_compl, (mem_powersetCard.mp hF).2]
  have lower : M.card * (n-k) ≤ (pairs M f).card := by
    rw [pair_count, ← smul_eq_mul]
    apply card_nsmul_le_sum
    intro F hF
    rcases hs _ hF with h|h <;> simp [f, h, card_compl]
    omega
  suffices (pairs M f).card ≤ (flags n k \ holes G k).card by
    have := card_sdiff_add_card_eq_card (show holes G k ⊆ flags n k from filter_subset _ _)
    omega
  apply card_le_card_of_injOn (fun p => (p.1.erase p.2, p.2))
  · rintro ⟨F,i⟩ h
    obtain ⟨hF, hi⟩ := pair_mem.mp h
    rcases hs _ hF with h|h
    · have hi' : i ∉ F := by simpa [f,h] using hi
      simp [flags,holes,h,hi',hm F hF]
    · have hi' : i ∈ F := by simpa [f,h] using hi
      simp [flags,holes,h,card_erase_of_mem hi',insert_erase hi',hm F hF]
  · rintro ⟨F,i⟩ h ⟨T,j⟩ h' e
    simp only [Prod.mk.injEq] at e
    obtain ⟨he,rfl⟩ := e
    have sub {A B : Finset (Fin n)} (ha' : i ∉ A) (hb' : A.erase i = B.erase i) : A ⊆ B := by
      rw [← erase_eq_of_notMem ha', hb']
      exact erase_subset _ _
    have hF := (pair_mem.mp h).1
    have hT := (pair_mem.mp h').1
    by_cases hi : i ∈ F
    · by_cases ht : i ∈ T
      · rw [← insert_erase hi,he,insert_erase ht]
      · exact Prod.ext (by exact (by_contradiction fun hn' => ha hT hF (Ne.symm hn') (sub ht he.symm))) rfl
    · exact Prod.ext (by exact (by_contradiction fun hn' => ha hF hT hn' (sub hi he))) rfl


/-- At every minimum-degree vertex, the complement of the open neighborhood is
a fort unless the vertex has an adjacent twin, giving a two-element fort. -/
theorem minimum_fort (u : Fin n) (h : ∀ x, G.degree u ≤ G.degree x) :
    IsFort G (G.neighborFinset u)ᶜ ∨
    ∃ v, G.Adj u v ∧ IsFort G {u,v} := by
  by_cases H : ∃ x, G.Adj u x ∧ (G.neighborFinset u).erase x = (G.neighborFinset x).erase u
  · obtain ⟨x,hx,e⟩ := H
    right
    refine ⟨x,hx,twins_fort hx.ne ?_⟩
    intro y yu yx
    simpa [yu,yx,G.adj_comm y u,G.adj_comm y x] using
      (show y ∈ (G.neighborFinset u).erase x ↔ y ∈ (G.neighborFinset x).erase u by rw [e])
  left
  refine ⟨⟨u, by simp⟩, ?_⟩
  rintro x hx ⟨y,_,hu⟩
  simp at hx
  have ey := hu u ⟨by simp,hx.symm⟩
  apply H
  refine ⟨x,hx,Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
  · intro z hz
    simp at hz ⊢
    refine ⟨hz.2.ne', ?_⟩
    exact of_not_not fun h' => hz.1 ((hu z ⟨by simpa using h',hz.2⟩).trans ey.symm)
  · rw [card_erase_of_mem (by simpa using hx), card_erase_of_mem (by simpa using hx.symm),
      G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree]
    exact Nat.sub_le_sub_right (h x) 1

theorem one_neighbor {u v : Fin n} {R : Finset (Fin n)}
    (h : R ⊆ ((G.neighborFinset u)ᶜ).erase u) (hv : G.Adj u v) :
    ¬ IsFort G (insert v R) := by
  intro hm
  refine hm.2 u (by simp [hv.ne, show u ∉ R from fun e => (mem_erase.mp (h e)).1 rfl])
    ⟨v, ⟨mem_insert_self _ _,hv⟩,?_⟩
  rintro x ⟨hx,ha⟩
  exact (mem_insert.mp hx).resolve_right fun he =>
    mem_compl.mp (mem_erase.mp (h he)).2 ((G.mem_neighborFinset u x).mpr ha)

theorem unique_insert {v w : Fin n} {A B S : Finset (Fin n)}
    (ha : A ⊆ Sᶜ) (hb : B ⊆ Sᶜ) (hv : v ∈ S) (hw : w ∈ S)
    (he : insert v A = insert w B) : v = w ∧ A = B := by
  have e := (mem_insert.mp (he ▸ mem_insert_self v A : v ∈ insert w B)).resolve_right
    (fun h => mem_compl.mp (hb h) hv)
  subst w
  exact ⟨rfl, by
    simpa [show v ∉ A from fun h => mem_compl.mp (ha h) hv,
      show v ∉ B from fun h => mem_compl.mp (hb h) hv] using congrArg (fun U => U.erase v) he⟩

/-- Each choice of one neighbor and k non-neighbors gives k unused flags. -/
theorem low {u : Fin n} :
    G.degree u * (n - G.degree u - 1).choose k * k ≤ (holes G k).card := by
  let U := ((G.neighborFinset u)ᶜ).erase u
  let S := G.neighborFinset u ×ˢ powersetCard k U
  have count : (pairs S Prod.snd).card = G.degree u * (n - G.degree u - 1).choose k * k := by
    rw [pair_count]
    calc
      _ = ∑ _p ∈ S, k := sum_congr rfl fun _ h => (mem_powersetCard.mp (mem_product.mp h).2).2
      _ = _ := by simp [S,U,card_erase_of_mem (show u ∈ (G.neighborFinset u)ᶜ by simp),card_compl]
  rw [← count]
  apply card_le_card_of_injOn (fun p => (insert p.1.1 (p.1.2.erase p.2),p.2))
  · rintro ⟨⟨v,R⟩,w⟩ hp
    simp only [mem_coe,pair_mem,S,mem_product,mem_powersetCard] at hp
    obtain ⟨⟨hv,hR,hk⟩,hw⟩ := hp
    have ha := (G.mem_neighborFinset u _).mp hv
    have hn : v ∉ R := fun e => mem_compl.mp (mem_erase.mp (hR e)).2 hv
    apply hole
    · rw [card_insert_of_notMem (by simp [hn]),card_erase_of_mem hw,hk]
      have := card_pos.mpr (show R.Nonempty from ⟨_,hw⟩)
      omega
    · simp [show w ≠ v from fun e => hn (e ▸ hw)]
    · exact one_neighbor ((erase_subset _ _).trans hR) ha
    · rw [insert_comm,insert_erase hw]
      exact fun h => one_neighbor hR ha h.1
  · rintro ⟨⟨v,R⟩,w⟩ h ⟨⟨a,T⟩,b⟩ h' e
    simp only [Prod.mk.injEq] at e
    obtain ⟨he,rfl⟩ := e
    simp only [mem_coe,pair_mem,S,mem_product,mem_powersetCard] at h h'
    obtain ⟨rfl,he'⟩ := unique_insert
      ((erase_subset _ _).trans (h.1.2.1.trans (erase_subset _ _)))
      ((erase_subset _ _).trans (h'.1.2.1.trans (erase_subset _ _))) h.1.1 h'.1.1 he
    rw [← insert_erase h.2,he',insert_erase h'.2]

/-- When the minimum degree is n-k, each upper minimal fort requires at least
(k+1)/2 vertices of minimum degree. Delete each vertex in turn. A witness to
failure of the fort condition has minimum degree and covers at most two members. -/
theorem cover (hd : ∀ u, n-k ≤ G.degree u)
    {Y : Finset (Fin n)} (hy : IsMinimalFort G Y) (hc : Y.card = k+1) (hk : 0 < k) :
    k+1 ≤ (univ.filter fun u => G.degree u = n-k).card * 2 := by
  let f u := Y \ ((G.neighborFinset u)ᶜ).erase u
  let g u := if (f u).card ≤ 2 then f u else ∅
  rw [← hc]
  apply le_trans _ (card_biUnion_le_card_mul _ g 2 (by intro u _; unfold g; split <;> simp_all))
  apply card_le_card
  intro x hx
  have hex : ∃ u, u ∉ Y.erase x ∧ ∃! v, v ∈ Y.erase x ∧ G.Adj u v := by
    by_contra! h
    exact hy.2 _ (erase_ssubset hx)
      ⟨card_pos.mp (by rw [card_erase_of_mem hx,hc]; omega),h⟩
  obtain ⟨u,hu,v,⟨hv,ha⟩,eq⟩ := hex
  have ht : (Y.erase x).erase v ⊆ ((G.neighborFinset u)ᶜ).erase u := by
    intro z hz
    obtain ⟨hne,hz⟩ := mem_erase.mp hz
    simp only [mem_erase,mem_compl,G.mem_neighborFinset]
    exact ⟨fun h => hu (h ▸ hz), fun h => hne (eq z ⟨hz,h⟩)⟩
  have hdeg := card_le_card ht
  rw [card_erase_of_mem hv,card_erase_of_mem hx,hc,card_erase_of_mem (by simp),
    card_compl,Fintype.card_fin,G.card_neighborFinset_eq_degree] at hdeg
  have h₂ : (f u).card ≤ 2 := by
    suffices f u ⊆ {x,v} from (card_le_card this).trans card_le_two
    intro z hz
    obtain ⟨hz,hn⟩ := mem_sdiff.mp hz
    by_contra he
    simp at he
    exact hn (ht (mem_erase.mpr ⟨he.2,mem_erase.mpr ⟨he.1,hz⟩⟩))
  have hx' : x ∈ f u := by
    refine mem_sdiff.mpr ⟨hx,?_⟩
    simp only [mem_erase,mem_compl,G.mem_neighborFinset]
    rintro ⟨hne,he⟩
    apply hy.1.2 u (fun h => hu (mem_erase.mpr ⟨hne.symm,h⟩))
    exact ⟨v,⟨(mem_erase.mp hv).2,ha⟩,fun z h =>
      eq z ⟨mem_erase.mpr ⟨fun e => he (e ▸ h.2),h.1⟩,h.2⟩⟩
  have hlt : G.degree u < n := by simpa using G.degree_lt_card_verts u
  exact mem_biUnion.mpr ⟨u,by simp; have := hd u; omega,by simpa [g,h₂] using hx'⟩

theorem high (hk : 3 ≤ k) (hn : k ≤ n-k) (hd : ∀ x, n-k ≤ G.degree x)
    (he : ∃ u, G.degree u = n-k) (hmin : ∀ F, IsFort G F → k ≤ F.card) :
    (k/2+1) * (n-k) ≤ (holes G k).card := by
  let W := univ.filter fun u => G.degree u = n-k
  let T u := (G.neighborFinset u)ᶜ
  have tc : ∀ u ∈ W, (T u).card = k := by
    intro u hu
    simp [W] at hu
    simp [T,card_compl,hu]
    omega
  have bound {u} (hu : u ∈ W) : IsFort G (T u) := by
    rcases minimum_fort u (fun x => (mem_filter.mp hu).2.trans_le (hd x)) with h|⟨v,_,h⟩
    · exact h
    · have := (hmin _ h).trans card_le_two
      omega
  by_cases hy : ∃ Y, IsMinimalFort G Y ∧ Y.card = k+1
  · obtain ⟨Y,hY,cY⟩ := hy
    have hw : k/2+1 ≤ W.card := by have := cover hd hY cY (by omega); unfold W; omega
    have eq : (pairs W (fun u => G.neighborFinset u)).card = W.card * (n-k) := by
      rw [pair_count, ← smul_eq_mul, ← sum_const]
      exact sum_congr rfl fun u hu => (mem_filter.mp hu).2
    apply (Nat.mul_le_mul_right (n-k) hw).trans
    rw [← eq]
    apply card_le_card_of_injOn (fun p => (insert p.2 ((T p.1).erase p.1), p.1))
    · rintro ⟨u,v⟩ h
      obtain ⟨hu,hv⟩ := pair_mem.mp h
      have hu' : u ∈ T u := by simp [T]
      have hv' : v ∉ T u := by simpa [T] using hv
      apply hole
      · rw [card_insert_of_notMem (by simp [hv']),card_erase_of_mem hu',tc _ hu]; omega
      · simp [((G.mem_neighborFinset u _).mp hv).ne]
      · exact one_neighbor (by exact subset_rfl) ((G.mem_neighborFinset u _).mp hv)
      · rw [insert_comm, insert_erase hu']
        exact fun h => h.2 _ (ssubset_insert hv') (bound hu)
    · rintro ⟨u,v⟩ h ⟨a,b⟩ h' e
      obtain ⟨e,rfl⟩ := Prod.mk.inj e
      exact Prod.ext rfl (unique_insert (erase_subset _ _) (erase_subset _ _)
        (pair_mem.mp h).2 (pair_mem.mp h').2 e).1
  · obtain ⟨u,hu⟩ := he
    let R := (T u).erase u
    let X v := insert v R
    have c (v) (hv : v ∈ G.neighborFinset u) : (X v).card = k := by
      have hv' : v ∉ T u := by simpa [T] using hv
      unfold X R
      rw [card_insert_of_notMem (by simp [hv']),
        card_erase_of_mem (by simp [T]),tc u (by simp [W,hu])]
      omega
    have eq : (pairs (G.neighborFinset u) (fun v => (X v)ᶜ)).card = (n-k)*(n-k) := by
      rw [pair_count]
      convert sum_congr (s₁ := G.neighborFinset u) rfl (g := fun _ => n-k)
        (fun v hv => ?_) using 1
      · simp [hu]
      · simp [card_compl,c v hv]
    apply (Nat.mul_le_mul_right (n-k) (show k/2+1 ≤ n-k by omega)).trans
    rw [← eq]
    apply card_le_card_of_injOn (fun p => (X p.1,p.2))
    · rintro ⟨v,w⟩ h
      obtain ⟨hv,hw⟩ := pair_mem.mp h
      have hw' := mem_compl.mp hw
      exact hole (c v hv) hw' (one_neighbor subset_rfl ((G.mem_neighborFinset u _).mp hv))
        (fun h' => hy ⟨_,h',by rw [card_insert_of_notMem hw',c v hv]⟩)
    · rintro ⟨v,w⟩ h ⟨a,b⟩ h' e
      exact Prod.ext (unique_insert (erase_subset _ _) (erase_subset _ _)
        (pair_mem.mp h).1 (pair_mem.mp h').1 (Prod.mk.inj e).1).1 (Prod.mk.inj e).2


/-- Quantitative deficit if all minimal forts have size k or k+1, k = ⌊n/2⌋. -/
theorem gap (hk : 3 ≤ k) (h : k = n/2)
    (hs : ∀ F, IsMinimalFort G F → F.card = k ∨ F.card = k+1) :
    (univ.filter (IsMinimalFort G)).card + (k/2+1) ≤ n.choose k := by
  have hm : ∀ F, IsFort G F → k ≤ F.card := by
    intro F hF
    obtain ⟨T,a,b⟩ := exists_minimal _ hF
    have := hs T b
    have := card_le_card a
    omega
  have H := budget (fun _ e => (mem_filter.mp e).2) (antichain G)
    (fun F e => hs F (mem_filter.mp e).2) (by omega)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < n-k by omega)
  rw [add_mul]
  refine le_trans (Nat.add_le_add_left ?_ _) H
  obtain ⟨u,_,hu⟩ := exists_min_image univ (fun u => G.degree u) ⟨⟨0,by omega⟩,mem_univ _⟩
  have hd x := hu x (mem_univ x)
  by_cases hu' : G.degree u < n-k
  · have hp : 0 < G.degree u := by
      rw [G.degree_pos_iff_exists_adj]
      by_contra! he
      have := hm {u} ⟨⟨u,by simp⟩,by
        rintro x _ ⟨v,⟨hv,ha⟩,_⟩
        rw [mem_singleton.mp hv] at ha
        exact he _ ha.symm⟩
      simp at this
      omega
    apply le_trans _ (low (u := u))
    have he : n-k-1 ≤ G.degree u * (n-G.degree u-1).choose k := by
      by_cases e : n-G.degree u-1 = k
      · simp [e]; omega
      · have := Nat.choose_le_choose k (show k+1 ≤ n-G.degree u-1 by omega)
        rw [Nat.choose_succ_self_right] at this
        exact (by omega : n-k-1 ≤ (n-G.degree u-1).choose k).trans (Nat.le_mul_of_pos_left _ hp)
    exact le_trans (by nlinarith only [show k ≤ n-k by omega,
      Nat.mul_le_mul_right (n-k) (show k/2+2 ≤ k by omega),
      (congrArg (· * k) (show n-k-1+1 = n-k by omega))]) (Nat.mul_le_mul_right _ he)
  apply high hk (by omega) (fun x => le_trans (by omega) (hd x)) _ hm
  rcases minimum_fort u hd with a|⟨v,_,a⟩
  · have := hm _ a
    simp [card_compl] at this
    exact ⟨u,by omega⟩
  · have := (hm _ a).trans card_le_two
    omega

end
end OMA.FortFlags

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/db00a0d20f97bd3e1ab8f5e0fefcdbd1bfad8c23/proofs/arxiv-2404.05963.lean#L449-L479 (via LTS Wiki)
open OMA.FortFlags OMA.S_arxiv_2404_05963 Finset in
theorem OMA.solution : type_of% @OMA.S_arxiv_2404_05963.main := by
  intro n hn G
  classical
  rw [show {F | IsMinimalFort G F} = ↑(univ.filter (IsMinimalFort G)) by ext; simp,
    Set.ncard_coe_finset]
  by_cases h : ∀ F, IsMinimalFort G F → F.card = n/2 ∨ F.card = n/2+1
  · have := gap (by omega) rfl h
    omega
  push Not at h
  obtain ⟨F,hF,h₁,h₂⟩ := h
  exact card_lt_of_small (antichain G) (mem_filter.mpr ⟨mem_univ _,hF⟩)
    (choose_lt_middle (card_le_n F) h₁ (by omega))
