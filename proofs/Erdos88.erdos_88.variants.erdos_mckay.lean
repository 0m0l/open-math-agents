import FormalConjectures.ErdosProblems.«88»

namespace OMA.E88
open SimpleGraph Finset
open scoped Classical

def targetEdges : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then bs.length else 0) + targetEdges bs

def IsThresholdEmbed {V : Type*} (G : SimpleGraph V) : List V → List Bool → Prop
  | [], [] => True
  | v :: vs, b :: bs => (∀ u ∈ vs, G.Adj v u ↔ b = true) ∧ IsThresholdEmbed G vs bs
  | _, _ => False

lemma exists_bits : ∀ h m : ℕ, m ≤ h * (h - 1) / 2 → ∃ bs : List Bool, bs.length = h ∧ targetEdges bs = m
  | 0, m, hm => ⟨[], rfl, by simp [targetEdges, show m = 0 by simpa using hm]⟩
  | h + 1, m, hm => by
    have htri : (h + 1) * h / 2 = h + h * (h - 1) / 2 := by
      rcases h with _ | k
      · simp
      · rw [show k + 1 + 1 = k + 2 from rfl, show (k + 2) * (k + 1) = 2 * (k + 1) + (k + 1) * k by ring,
          Nat.add_sub_cancel, Nat.mul_add_div (by norm_num)]
    rw [Nat.add_sub_cancel, htri] at hm
    by_cases hle : h ≤ m
    · obtain ⟨bs, hlen, hsum⟩ := exists_bits h (m - h) (by omega)
      exact ⟨true :: bs, by simp [hlen], by simp [targetEdges, hlen, hsum]; omega⟩
    · have hle_tri : m ≤ h * (h - 1) / 2 := by
        rcases h with _ | _ | k
        · omega
        · omega
        · have : 2 * m ≤ (k + 1 + 1) * (k + 1) := by nlinarith
          simp only [Nat.add_sub_cancel]; omega
      obtain ⟨bs, hlen, hsum⟩ := exists_bits h m hle_tri
      exact ⟨false :: bs, by simp [hlen], by simp [targetEdges, hsum]⟩

noncomputable def indEdges {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e => ∀ u ∈ e, u ∈ S

lemma induce_ncard {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    (G.induce (S : Set V)).edgeSet.ncard = (indEdges G S).card := by
  rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  refine card_bij (fun e _ => e.map Subtype.val) (fun e he => ?_) (fun _ _ _ _ h => Sym2.map.injective Subtype.val_injective h) (fun e he => ?_)
  · rw [Set.Finite.mem_toFinset] at he; rw [indEdges, mem_filter]
    exact ⟨mem_edgeFinset.2 (by induction e using Sym2.ind with | _ a b => simpa [mem_edgeSet] using he),
      fun u hu => by obtain ⟨x, _, rfl⟩ := Sym2.mem_map.1 hu; exact x.2⟩
  · rw [indEdges, mem_filter, mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ a b => exact ⟨s(⟨a, he.2 a (Sym2.mem_mk_left ..)⟩, ⟨b, he.2 b (Sym2.mem_mk_right ..)⟩), (Set.Finite.mem_toFinset _).2 he.1, by simp⟩

lemma indEdges_empty {V : Type*} [Fintype V] (G : SimpleGraph V) : (indEdges G ∅).card = 0 :=
  card_eq_zero.2 <| eq_empty_iff_forall_notMem.2 fun e he => by
    induction e using Sym2.ind with | _ a b => exact notMem_empty a ((mem_filter.1 he).2 a (Sym2.mem_mk_left ..))

lemma card_threshold {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∀ (vs : List V) (bs : List Bool), vs.length = bs.length → vs.Nodup → IsThresholdEmbed G vs bs →
      (G.induce (vs.toFinset : Set V)).edgeSet.ncard = targetEdges bs
  | [], [], _, _, _ => by rw [induce_ncard]; simpa [targetEdges] using indEdges_empty G
  | v :: vs, b :: bs, hlen, hnd, ⟨hadj, hrest⟩ => by
    rw [induce_ncard]
    obtain ⟨hv', hnd'⟩ := List.nodup_cons.1 hnd
    have hv : v ∉ vs.toFinset := by simpa using hv'
    have hlen' : vs.length = bs.length := by simpa using hlen
    let S := vs.toFinset; let star := (S.filter (G.Adj v)).image (s(v, ·))
    have hunion : indEdges G (insert v S) = indEdges G S ∪ star := by
      ext e; simp only [indEdges, star, mem_union, mem_filter, mem_image, mem_edgeFinset]
      induction e using Sym2.ind with
      | _ a b =>
        constructor
        · rintro ⟨ha, hsub⟩
          have haS := mem_insert.1 (hsub a (Sym2.mem_mk_left ..)); have hbS := mem_insert.1 (hsub b (Sym2.mem_mk_right ..))
          rcases haS with rfl | haS <;> rcases hbS with rfl | hbS
          · exact (G.ne_of_adj ha rfl).elim
          · exact Or.inr ⟨b, ⟨hbS, ha⟩, rfl⟩
          · exact Or.inr ⟨a, ⟨haS, ha.symm⟩, Sym2.eq_swap⟩
          · exact Or.inl ⟨ha, fun u hu => by rcases Sym2.mem_iff.1 hu with rfl | rfl <;> assumption⟩
        · rintro (⟨ha, hsub⟩ | ⟨u, ⟨huS, ha⟩, hsu⟩)
          · exact ⟨ha, fun u hu => mem_insert_of_mem (hsub u hu)⟩
          · rw [← hsu]; exact ⟨ha, fun x hx => by rcases Sym2.mem_iff.1 hx with rfl | rfl; exact mem_insert_self ..; exact mem_insert_of_mem huS⟩
    have hdisj : Disjoint (indEdges G S) star := disjoint_left.2 fun e h1 h2 => by
      obtain ⟨u, _, rfl⟩ := mem_image.1 h2; exact hv ((mem_filter.1 h1).2 v (Sym2.mem_mk_left ..))
    have hsc : star.card = (S.filter (G.Adj v)).card := card_image_of_injOn fun u₁ hu₁ u₂ _ heq => by
      rcases Sym2.eq_iff.1 heq with ⟨_, rfl⟩ | ⟨_, h⟩
      · rfl
      · exact (hv (h ▸ (mem_filter.1 hu₁).1)).elim
    have ih := card_threshold G vs bs hlen' hnd' hrest; rw [induce_ncard] at ih
    rw [List.toFinset_cons, hunion, card_union_of_disjoint hdisj, hsc, ih, targetEdges]
    have hdeg : (S.filter (G.Adj v)).card = if b then bs.length else 0 := by
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, card_eq_zero, eq_empty_iff_forall_notMem, mem_filter, S, List.mem_toFinset]
        exact fun u ⟨hu, hvu⟩ => Bool.false_ne_true ((hadj u hu).1 hvu)
      · rw [show S.filter (G.Adj v) = S by ext u; simp only [mem_filter, S, List.mem_toFinset, and_iff_left_iff_imp]; exact fun hu => (hadj u hu).2 rfl,
          List.toFinset_card_of_nodup hnd', hlen']; simp
    rw [hdeg, add_comm]
  | [], _ :: _, hlen, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _ => by simp at hlen

structure ValidPool {V : Type*} (G : SimpleGraph V) (K I U : Finset V) : Prop where
  clique : G.IsClique (K : Set V)
  indep : G.IsIndepSet (I : Set V)
  disjK : Disjoint K U
  disjI : Disjoint I U
  adjK : ∀ x ∈ K, ∀ u ∈ U, G.Adj x u
  nadjI : ∀ x ∈ I, ∀ u ∈ U, ¬ G.Adj x u

lemma embed_aux {V : Type*} [Fintype V] (G : SimpleGraph V) (η : ℝ) (hη0 : 0 < η) (hη8 : η ≤ 1 / 8) :
    ∀ (N : ℕ) (bs : List Bool) (K I U : Finset V), ValidPool G K I U →
      bs.length + (G.cliqueNum + G.indepNum - (K.card + I.card)) ≤ N →
      1 / η ≤ (U.card : ℝ) * (1 - 2 * η) ^ (G.cliqueNum + G.indepNum - (K.card + I.card)) * η ^ bs.length →
      ∃ vs : List V, vs.length = bs.length ∧ vs.Nodup ∧ (∀ v ∈ vs, v ∈ U) ∧ IsThresholdEmbed G vs bs
  | 0, [], _, _, _, _, _, _ => ⟨[], rfl, List.nodup_nil, by simp, trivial⟩
  | 0, _ :: _, _, _, _, _, hN, _ => by simp at hN
  | _ + 1, [], _, _, _, _, _, _ => ⟨[], rfl, List.nodup_nil, by simp, trivial⟩
  | N + 1, b :: bs', K, I, U, hp, hN, hsize => by
    have hKle := hp.clique.card_le_cliqueNum; have hIle := hp.indep.card_le_indepNum
    have h12 : 0 < 1 - 2 * η := by linarith
    set rem := G.cliqueNum + G.indepNum - (K.card + I.card)
    have hpow1 : (1 - 2 * η) ^ rem * η ^ (b :: bs').length ≤ 1 :=
      mul_le_one₀ (pow_le_one₀ h12.le (by linarith)) (pow_nonneg hη0.le _) (pow_le_one₀ hη0.le (by linarith))
    have hUge : 1 / η ≤ U.card := by
      have : (U.card : ℝ) * (1 - 2 * η) ^ rem * η ^ (b :: bs').length ≤ U.card * 1 := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hpow1 (Nat.cast_nonneg _)
      linarith
    have h1ηU : 1 ≤ η * U.card := by have := mul_le_mul_of_nonneg_left hUge hη0.le; rwa [mul_one_div_cancel hη0.ne'] at this
    have hUne : U.Nonempty := nonempty_iff_ne_empty.2 fun h => by subst h; simp at h1ηU; linarith
    have hsplit {w : V} (hw : w ∈ U) : (U.filter (G.Adj w)).card + ((U.erase w).filter fun u => ¬ G.Adj w u).card + 1 = U.card := by
      have heq : U.filter (G.Adj w) = (U.erase w).filter (G.Adj w) := by
        ext u; simp only [mem_filter, mem_erase]; exact ⟨fun ⟨hu, h⟩ => ⟨⟨fun e => G.ne_of_adj (e ▸ h) rfl, hu⟩, h⟩, fun ⟨⟨_, hu⟩, h⟩ => ⟨hu, h⟩⟩
      rw [heq, card_filter_add_card_filter_not, card_erase_of_mem hw]; have := one_le_card.2 ⟨w, hw⟩; omega
    have hstep_rem {U₁ : Finset V} (hrem : 1 ≤ rem) (hU₁ : (1 - 2 * η) * U.card ≤ U₁.card) :
        1 / η ≤ (U₁.card : ℝ) * (1 - 2 * η) ^ (rem - 1) * η ^ (b :: bs').length := by
      refine hsize.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hη0.le _))
      have hp' : (1 - 2 * η) ^ rem = (1 - 2 * η) * (1 - 2 * η) ^ (rem - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hrem, pow_succ']
      rw [hp', ← mul_assoc, mul_comm (U.card : ℝ) (1 - 2 * η)]; exact mul_le_mul_of_nonneg_right hU₁ (pow_nonneg h12.le _)
    have hstep_bs {U₁ : Finset V} (hU₁ : η * U.card ≤ U₁.card) :
        1 / η ≤ (U₁.card : ℝ) * (1 - 2 * η) ^ rem * η ^ bs'.length := by
      refine hsize.trans ?_; simp only [List.length_cons, pow_succ']
      have := mul_le_mul_of_nonneg_right hU₁ (mul_nonneg (pow_nonneg h12.le rem) (pow_nonneg hη0.le bs'.length)); linarith
    cases b
    · by_cases hpeel : ∃ w ∈ U, (((U.erase w).filter fun u => ¬ G.Adj w u).card : ℝ) < η * U.card
      · obtain ⟨w, hwU, hwlt⟩ := hpeel; let K₁ := insert w K; let U₁ := U.filter (G.Adj w)
        have hsub : U₁ ⊆ U := filter_subset ..
        have hp₁ : ValidPool G K₁ I U₁ := ⟨fun x hx y hy hxy => by
            simp only [K₁, coe_insert, Set.mem_insert_iff, mem_coe] at hx hy
            rcases hx with rfl | hx <;> rcases hy with rfl | hy
            · exact (hxy rfl).elim
            · exact (hp.adjK y hy x hwU).symm
            · exact hp.adjK x hx y hwU
            · exact hp.clique hx hy hxy,
          hp.indep, disjoint_insert_left.2 ⟨by simp only [U₁, mem_filter, not_and]; exact fun _ h => G.ne_of_adj h rfl, hp.disjK.mono_right hsub⟩,
          hp.disjI.mono_right hsub, fun x hx u hu => by rcases mem_insert.1 hx with rfl | hx; exact (mem_filter.1 hu).2; exact hp.adjK x hx u (hsub hu),
          fun x hx u hu => hp.nadjI x hx u (hsub hu)⟩
        have hK₁c : K₁.card = K.card + 1 := card_insert_of_notMem (disjoint_right.1 hp.disjK hwU)
        have hK₁le := hp₁.clique.card_le_cliqueNum
        have hU₁ge : (1 - 2 * η) * U.card ≤ U₁.card := by
          have : (U₁.card : ℝ) + (((U.erase w).filter fun u => ¬ G.Adj w u).card : ℝ) + 1 = U.card := by exact_mod_cast hsplit hwU
          linarith
        obtain ⟨vs, h1, h2, h3, h4⟩ := embed_aux G η hη0 hη8 N (false :: bs') K₁ I U₁ hp₁ (by omega)
          (by rw [show G.cliqueNum + G.indepNum - (K₁.card + I.card) = rem - 1 by omega]; exact hstep_rem (by omega) hU₁ge)
        exact ⟨vs, h1, h2, fun v hv => hsub (h3 v hv), h4⟩
      · push Not at hpeel; obtain ⟨v, hvU⟩ := hUne; let U₁ := (U.erase v).filter fun u => ¬ G.Adj v u
        have hsub : U₁ ⊆ U := (filter_subset ..).trans (erase_subset ..)
        have hp₁ : ValidPool G K I U₁ := ⟨hp.clique, hp.indep, hp.disjK.mono_right hsub, hp.disjI.mono_right hsub,
          fun x hx u hu => hp.adjK x hx u (hsub hu), fun x hx u hu => hp.nadjI x hx u (hsub hu)⟩
        obtain ⟨vs', h1, h2, h3, h4⟩ := embed_aux G η hη0 hη8 N bs' K I U₁ hp₁ (by simp at hN; omega) (hstep_bs (hpeel v hvU))
        refine ⟨v :: vs', by simp [h1], List.nodup_cons.2 ⟨fun h => by have := h3 v h; simp [U₁] at this, h2⟩,
          fun u hu => by rcases List.mem_cons.1 hu with rfl | hu'; exact hvU; exact hsub (h3 u hu'),
          ⟨fun u hu => by simp [(mem_filter.1 (h3 u hu)).2], h4⟩⟩
    · by_cases hpeel : ∃ w ∈ U, ((U.filter (G.Adj w)).card : ℝ) < η * U.card
      · obtain ⟨w, hwU, hwlt⟩ := hpeel; let I₁ := insert w I; let U₁ := (U.erase w).filter fun u => ¬ G.Adj w u
        have hsub : U₁ ⊆ U := (filter_subset ..).trans (erase_subset ..)
        have hp₁ : ValidPool G K I₁ U₁ := ⟨hp.clique, fun x hx y hy hxy => by
            simp only [I₁, coe_insert, Set.mem_insert_iff, mem_coe] at hx hy
            rcases hx with rfl | hx <;> rcases hy with rfl | hy
            · exact (hxy rfl).elim
            · exact fun h => hp.nadjI y hy x hwU h.symm
            · exact hp.nadjI x hx y hwU
            · exact hp.indep hx hy hxy,
          hp.disjK.mono_right hsub, disjoint_insert_left.2 ⟨by simp [U₁], hp.disjI.mono_right hsub⟩,
          fun x hx u hu => hp.adjK x hx u (hsub hu),
          fun x hx u hu => by rcases mem_insert.1 hx with rfl | hx; exact (mem_filter.1 hu).2; exact hp.nadjI x hx u (hsub hu)⟩
        have hI₁c : I₁.card = I.card + 1 := card_insert_of_notMem (disjoint_right.1 hp.disjI hwU)
        have hI₁le := hp₁.indep.card_le_indepNum
        have hU₁ge : (1 - 2 * η) * U.card ≤ U₁.card := by
          have : ((U.filter (G.Adj w)).card : ℝ) + U₁.card + 1 = U.card := by exact_mod_cast hsplit hwU
          linarith
        obtain ⟨vs, h1, h2, h3, h4⟩ := embed_aux G η hη0 hη8 N (true :: bs') K I₁ U₁ hp₁ (by omega)
          (by rw [show G.cliqueNum + G.indepNum - (K.card + I₁.card) = rem - 1 by omega]; exact hstep_rem (by omega) hU₁ge)
        exact ⟨vs, h1, h2, fun v hv => hsub (h3 v hv), h4⟩
      · push Not at hpeel; obtain ⟨v, hvU⟩ := hUne; let U₁ := U.filter (G.Adj v)
        have hsub : U₁ ⊆ U := filter_subset ..
        have hp₁ : ValidPool G K I U₁ := ⟨hp.clique, hp.indep, hp.disjK.mono_right hsub, hp.disjI.mono_right hsub,
          fun x hx u hu => hp.adjK x hx u (hsub hu), fun x hx u hu => hp.nadjI x hx u (hsub hu)⟩
        obtain ⟨vs', h1, h2, h3, h4⟩ := embed_aux G η hη0 hη8 N bs' K I U₁ hp₁ (by simp at hN; omega) (hstep_bs (hpeel v hvU))
        refine ⟨v :: vs', by simp [h1], List.nodup_cons.2 ⟨fun h => G.ne_of_adj (mem_filter.1 (h3 v h)).2 rfl, h2⟩,
          fun u hu => by rcases List.mem_cons.1 hu with rfl | hu'; exact hvU; exact hsub (h3 u hu'),
          ⟨fun u hu => by simp [(mem_filter.1 (h3 u hu)).2], h4⟩⟩

end OMA.E88

open OMA.E88 SimpleGraph Finset

theorem OMA.solution : type_of% @Erdos88.erdos_88.variants.erdos_mckay := fun ε hε => by
  let η : ℝ := min (1 / 8) (1 / (16 * ε))
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη8 : η ≤ 1 / 8 := min_le_left ..
  have h8ηε : 8 * η * ε ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_right (min_le_right (1 / 8) (1 / (16 * ε))) (by positivity : (0 : ℝ) ≤ 16 * ε)
    rw [one_div_mul_cancel (by positivity)] at this
    linarith
  have hlog_inv : 0 < Real.log (1 / η) := Real.log_pos (by rw [lt_div_iff₀ hη0]; linarith)
  let c : ℝ := 1 / (4 * Real.log (1 / η)); have hc0 : 0 < c := by positivity
  let L₀ : ℝ := max 1 (16 * Real.log (1 / η)); have hL₀0 : 0 < L₀ := by linarith [le_max_left 1 (16 * Real.log (1 / η))]
  let δ : ℝ := min (c ^ 2 / 16) (1 / (2 * L₀ ^ 2))
  refine ⟨δ, lt_min (by positivity) (by positivity), fun n G hcl hind m hm => ?_⟩
  have hlog_pos : 0 < Real.log n := pos_of_mul_pos_right ((Nat.cast_nonneg _).trans_lt hcl) hε.le
  have hn1 : 1 ≤ n := by
    rcases n with _ | k
    · simp at hlog_pos
    · omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  by_cases hbig : L₀ ≤ Real.log n
  · have hlog16 : 16 * Real.log (1 / η) ≤ Real.log n := (le_max_right ..).trans hbig
    have hc4 : 4 ≤ c * Real.log n := by
      rw [show c * Real.log n = Real.log n / (4 * Real.log (1 / η)) by simp [c, div_eq_mul_inv, mul_comm], le_div_iff₀ (by positivity)]; linarith
    let h := ⌊c * Real.log n⌋₊
    have hh4 : 4 ≤ h := Nat.le_floor hc4
    have hh_le : (h : ℝ) ≤ c * Real.log n := Nat.floor_le (by positivity)
    have hh_gt : c * Real.log n - 1 < h := Nat.sub_one_lt_floor _
    have hm_tri : m ≤ h * (h - 1) / 2 := by
      have h2dvd : 2 ∣ h * (h - 1) := by
        rcases Nat.even_or_odd h with ⟨t, ht⟩ | ⟨t, ht⟩
        · exact ⟨t * (h - 1), by rw [ht]; ring⟩
        · exact ⟨h * t, by rw [show h - 1 = 2 * t by omega]; ring⟩
      have hcast : ((h * (h - 1) / 2 : ℕ) : ℝ) = (h : ℝ) * ((h : ℝ) - 1) / 2 := by
        rw [Nat.cast_div h2dvd (by norm_num), Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_ofNat]
      have hh4' : (4 : ℝ) ≤ h := by exact_mod_cast hh4
      have hreal : (m : ℝ) ≤ (h : ℝ) * ((h : ℝ) - 1) / 2 :=
        hm.trans ((mul_le_mul_of_nonneg_right (min_le_left ..) (sq_nonneg _)).trans (by nlinarith))
      exact_mod_cast hcast ▸ hreal
    obtain ⟨bs, hbs_len, hbs_sum⟩ := exists_bits h m hm_tri
    have hpool0 : ValidPool G (∅ : Finset (Fin n)) ∅ univ := ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
    have hsize0 : 1 / η ≤ ((univ : Finset (Fin n)).card : ℝ) * (1 - 2 * η) ^ (G.cliqueNum + G.indepNum - ((∅ : Finset (Fin n)).card + (∅ : Finset (Fin n)).card)) * η ^ bs.length := by
      simp only [card_univ, Fintype.card_fin, card_empty, add_zero, Nat.sub_zero, hbs_len]
      set B := G.cliqueNum + G.indepNum
      have hB_lt : (B : ℝ) < 2 * ε * Real.log n := by simp only [B, Nat.cast_add]; linarith
      have hbase : Real.exp (-4 * η) ≤ 1 - 2 * η := by
        rw [show -4 * η = -(4 * η) by ring, Real.exp_neg, inv_le_iff_one_le_mul₀' (Real.exp_pos _)]
        nlinarith [mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (4 * η)] : 1 + 4 * η ≤ Real.exp (4 * η)) (by linarith : 0 ≤ 1 - 2 * η)]
      have ht1 : Real.exp (-(1 / 2 : ℝ) * Real.log n) ≤ (1 - 2 * η) ^ B :=
        (Real.exp_le_exp.2 (by nlinarith)).trans <| (Real.exp_le_exp.2 (by nlinarith : -(8 * η * ε) * Real.log n ≤ -4 * η * B)).trans <|
          (by rw [← Real.exp_nat_mul]; congr 1; ring : Real.exp (-4 * η * B) = Real.exp (-4 * η) ^ B).trans_le (pow_le_pow_left₀ (Real.exp_pos _).le hbase B)
      have ht2 : Real.exp (-(1 / 4 : ℝ) * Real.log n) ≤ η ^ h := by
        have hhb : (h : ℝ) * Real.log (1 / η) ≤ (1 / 4 : ℝ) * Real.log n := by
          have := mul_le_mul_of_nonneg_right hh_le hlog_inv.le
          have : c * Real.log n * Real.log (1 / η) = (1 / 4 : ℝ) * Real.log n := by simp only [c]; field_simp [hlog_inv.ne']
          linarith
        calc Real.exp (-(1 / 4 : ℝ) * Real.log n) ≤ Real.exp (-((h : ℝ) * Real.log (1 / η))) := Real.exp_le_exp.2 (by linarith)
          _ = Real.exp (-Real.log (1 / η)) ^ h := by rw [← Real.exp_nat_mul]; congr 1; ring
          _ = η ^ h := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]
      calc 1 / η = Real.exp (Real.log (1 / η)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp ((1 / 4 : ℝ) * Real.log n) := Real.exp_le_exp.2 (by linarith)
        _ = Real.exp (Real.log n) * Real.exp (-(1 / 2 : ℝ) * Real.log n) * Real.exp (-(1 / 4 : ℝ) * Real.log n) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ = (n : ℝ) * Real.exp (-(1 / 2 : ℝ) * Real.log n) * Real.exp (-(1 / 4 : ℝ) * Real.log n) := by rw [Real.exp_log hn_pos]
        _ ≤ (n : ℝ) * (1 - 2 * η) ^ B * η ^ h :=
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht1 hn_pos.le) (Real.exp_pos _).le).trans
            (mul_le_mul_of_nonneg_left ht2 (mul_nonneg hn_pos.le (pow_nonneg (by linarith) B)))
    obtain ⟨vs, h1, h2, _, h4⟩ := embed_aux G η hη0 hη8 (bs.length + (G.cliqueNum + G.indepNum)) bs ∅ ∅ univ hpool0 (by simp) hsize0
    exact ⟨vs.toFinset, by convert (card_threshold G vs bs h1 h2 h4).trans hbs_sum⟩
  · push Not at hbig
    have hm1 : (m : ℝ) < 1 := calc
      (m : ℝ) ≤ δ * Real.log n ^ 2 := hm
      _ ≤ (1 / (2 * L₀ ^ 2)) * Real.log n ^ 2 := mul_le_mul_of_nonneg_right (min_le_right ..) (sq_nonneg _)
      _ < (1 / (2 * L₀ ^ 2)) * L₀ ^ 2 := mul_lt_mul_of_pos_left (by nlinarith) (by positivity)
      _ = 1 / 2 := by field_simp [hL₀0.ne']
      _ < 1 := by norm_num
    have hm0 : m = 0 := by
      have : m < 1 := by exact_mod_cast hm1
      omega
    exact ⟨∅, by rw [hm0, induce_ncard, indEdges_empty]⟩
