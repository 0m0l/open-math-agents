import OMAStatements.S_mo_160481
import Mathlib

open scoped BigOperators

namespace OMA.S_mo_160481

lemma avg_nocyc {n : ℕ} (stat : Edges n → ℚ) (G : Edges n) (h : cycles G = ∅) (t : ℕ) :
    average stat t G = stat G := by
  cases t with
  | zero => rfl
  | succ t => simp [average, h]

lemma pw_cons {n t : ℕ} (G a : Edges n) (q : Fin (t + 1) → Edges n) :
    pathWeight G (Fin.cons a q : Fin (t + 2) → Edges n) =
      if a = G then transition G (q 0) * pathWeight (q 0) q else 0 := by
  unfold pathWeight
  rw [Fin.prod_univ_succ]
  by_cases ha : a = G
  · subst ha
    simp only [Fin.cons_zero, if_true, Fin.castSucc_zero, Fin.succ_zero_eq_one]
    congr 1
  · simp [ha]

lemma pw_eq {n t : ℕ} (H : Edges n) (q : Fin (t + 1) → Edges n) :
    pathWeight H q = if q 0 = H then pathWeight (q 0) q else 0 := by
  by_cases h : q 0 = H
  · subst h; simp
  · simp [pathWeight, h]

lemma trans_sum {n t : ℕ} (stat : Edges n → ℚ) (G : Edges n) :
    ∑ H : Edges n, transition G H * average stat t H = average stat (t + 1) G := by
  classical
  by_cases h : cycles G = ∅
  · simp only [transition, h, if_true]
    rw [Finset.sum_eq_single G (fun b _ hb => by simp [hb]) (by simp)]
    simp [avg_nocyc stat G h, average, h]
  · simp only [transition, h, if_false, average]
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [Finset.sum_div]
    simp_rw [Finset.sum_div, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [Finset.sum_eq_single (G \ C) (fun b _ hb => by simp [hb]) (by simp)]
    simp [div_eq_inv_mul]

theorem part1 {n : ℕ} (stat : Edges n → ℚ) : ∀ (t : ℕ) (G : Edges n),
    average stat t G = ∑ p : Fin (t + 1) → Edges n, pathWeight G p * stat (p (Fin.last t)) := by
  intro t
  induction t with
  | zero =>
    intro G
    rw [← (Equiv.funUnique (Fin 1) (Edges n)).symm.sum_comp]
    simp [pathWeight, average]
  | succ t ih =>
    intro G
    rw [← (Fin.consEquiv fun _ : Fin (t + 2) => Edges n).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk]
    simp only [pw_cons]
    have hlast : ∀ (a : Edges n) (q : Fin (t + 1) → Edges n),
        (Fin.cons a q : Fin (t + 2) → Edges n) (Fin.last (t + 1)) = q (Fin.last t) := by
      intro a q
      rw [← Fin.succ_last, Fin.cons_succ]
    simp only [hlast, ite_mul, zero_mul]
    rw [Finset.sum_eq_single G (fun b _ hb => by simp [hb]) (by simp)]
    simp only [if_true]
    have key : ∀ q : Fin (t + 1) → Edges n,
        transition G (q 0) * pathWeight (q 0) q * stat (q (Fin.last t)) =
        ∑ H : Edges n, transition G H * (pathWeight H q * stat (q (Fin.last t))) := by
      intro q
      rw [Finset.sum_eq_single (q 0) (fun b _ hb => by rw [pw_eq b q, if_neg (Ne.symm hb)]; simp)
        (by simp)]
      ring
    simp_rw [key]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ← ih]
    exact (trans_sum stat G).symm


lemma edge_eq_iff {n : ℕ} (a b a' b' : Fin n) :
    edge a b = edge a' b' ↔ (a = a' ∧ b = b') ∨ (a = b' ∧ b = a') := by
  simp only [edge, Prod.ext_iff, Fin.ext_iff, min_def, max_def, Fin.le_def]
  split_ifs <;> omega

lemma edge_comm {n : ℕ} (a b : Fin n) : edge a b = edge b a := by
  rw [edge_eq_iff]; right; exact ⟨rfl, rfl⟩

lemma edge_incident {n : ℕ} (a b v : Fin n) :
    ((edge a b).1 = v ∨ (edge a b).2 = v) ↔ (a = v ∨ b = v) := by
  simp only [edge, Fin.ext_iff, min_def, max_def, Fin.le_def]
  split_ifs <;> omega

lemma succ_val {k : ℕ} (i : Fin k) : (successor i).val = if i.val + 1 = k then 0 else i.val + 1 := by
  simp only [successor]
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

lemma succ_inj {k : ℕ} : Function.Injective (successor : Fin k → Fin k) := by
  intro i j h
  have := congrArg Fin.val h
  rw [succ_val, succ_val] at this
  ext
  split_ifs at this <;> omega

lemma edgemap_inj {n k : ℕ} (hk : 3 ≤ k) (c : Fin k → Fin n) (hc : Function.Injective c) :
    Function.Injective (fun i => edge (c i) (c (successor i))) := by
  intro i j h
  simp only at h
  rw [edge_eq_iff] at h
  rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact hc h1
  · have e1 := congrArg Fin.val (hc h1)
    have e2 := congrArg Fin.val (hc h2)
    rw [succ_val] at e1 e2
    have hi := i.isLt
    have hj := j.isLt
    ext
    split_ifs at e1 e2 <;> omega

lemma cycle_data {n : ℕ} {G C : Edges n} (hC : C ∈ cycles G) :
    C ⊆ G ∧ ∃ k : ℕ, 3 ≤ k ∧ ∃ c : Fin k → Fin n, Function.Injective c ∧
      C = Finset.univ.image (fun i => edge (c i) (c (successor i))) := by
  classical
  unfold cycles at hC
  rw [Finset.mem_filter, Finset.mem_powerset] at hC
  convert hC

lemma cycle_card {n : ℕ} {G C : Edges n} (hC : C ∈ cycles G) : 3 ≤ C.card := by
  obtain ⟨_, k, hk, c, hc, rfl⟩ := cycle_data hC
  rw [Finset.card_image_of_injective _ (edgemap_inj hk c hc), Finset.card_univ, Fintype.card_fin]
  exact hk


lemma cycle_deg_even {n : ℕ} {G C : Edges n} (hC : C ∈ cycles G) (v : Fin n) :
    Even (C.filter (fun e => e.1 = v ∨ e.2 = v)).card := by
  classical
  obtain ⟨_, k, hk, c, hc, rfl⟩ := cycle_data hC
  rw [Finset.filter_image, Finset.card_image_of_injective _ (edgemap_inj hk c hc)]
  simp only [Function.comp_def, edge_incident]
  by_cases hv : ∃ j, c j = v
  · obtain ⟨j, rfl⟩ := hv
    obtain ⟨i0, hi0⟩ := Finite.injective_iff_surjective.mp (succ_inj (k := k)) j
    have hne : j ≠ i0 := by
      intro h
      subst h
      have := congrArg Fin.val hi0
      rw [succ_val] at this
      split_ifs at this <;> omega
    have : Finset.univ.filter (fun i => c i = c j ∨ c (successor i) = c j) = {j, i0} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, hc.eq_iff]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (succ_inj (h.trans hi0.symm))
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (h ▸ hi0)
    rw [this, Finset.card_pair hne]
    exact even_two
  · push_neg at hv
    have : Finset.univ.filter (fun i => c i = v ∨ c (successor i) = v) = ∅ := by
      ext i
      simp [hv]
    rw [this]
    exact ⟨0, rfl⟩

lemma deg_sdiff {n : ℕ} {G C : Edges n} (hCG : C ⊆ G) (v : Fin n) :
    degree (G \ C) v + degree C v = degree G v := by
  classical
  unfold degree
  conv_rhs => rw [← Finset.sdiff_union_of_subset hCG]
  rw [Finset.filter_union, Finset.card_union_of_disjoint
    (Finset.disjoint_filter_filter Finset.sdiff_disjoint)]

lemma step {n : ℕ} {G H : Edges n} (h : transition G H ≠ 0) :
    (cycles G = ∅ ∧ H = G) ∨ (∃ C ∈ cycles G, H = G \ C) := by
  classical
  unfold transition at h
  simp only at h
  split_ifs at h with h1 h2
  · exact Or.inl ⟨h1, h2⟩
  · exact absurd rfl h
  · right
    have hc : ((cycles G).filter fun C => H = G \ C).card ≠ 0 := by
      intro h0
      rw [h0] at h
      simp at h
    obtain ⟨C, hC⟩ := Finset.card_ne_zero.mp hc
    rw [Finset.mem_filter] at hC
    exact ⟨C, hC.1, hC.2⟩

lemma edge_lt {n : ℕ} {a b : Fin n} (h : a ≠ b) : (edge a b).1 < (edge a b).2 := by
  simp only [edge, min_def, max_def, Fin.lt_def, Fin.le_def]
  have := Fin.val_ne_of_ne h
  split_ifs <;> omega

lemma edge_self_of_lt {n : ℕ} {e : Fin n × Fin n} (h : e.1 < e.2) : edge e.1 e.2 = e := by
  simp only [edge, min_eq_left h.le, max_eq_right h.le]

lemma deg_complete {n : ℕ} (v : Fin n) : degree (complete n) v = n - 1 := by
  classical
  unfold degree
  have : (complete n).filter (fun e => e.1 = v ∨ e.2 = v) =
      (Finset.univ.erase v).image (fun w => edge v w) := by
    ext e
    simp only [complete, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_erase, ne_eq, and_true]
    constructor
    · rintro ⟨hlt, h | h⟩
      · refine ⟨e.2, fun h' => ?_, ?_⟩
        · rw [h'] at hlt; rw [h] at hlt; exact lt_irrefl _ hlt
        · rw [← h]; exact edge_self_of_lt hlt
      · refine ⟨e.1, fun h' => ?_, ?_⟩
        · rw [h'] at hlt; rw [h] at hlt; exact lt_irrefl _ hlt
        · rw [← h, edge_comm]; exact edge_self_of_lt hlt
    · rintro ⟨w, hw, rfl⟩
      exact ⟨edge_lt (Ne.symm hw), (edge_incident v w v).mpr (Or.inl rfl)⟩
  rw [this, Finset.card_image_of_injOn, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin]
  intro w hw w' hw' h
  simp only [Finset.coe_erase, Set.mem_diff, Set.mem_singleton_iff] at hw hw'
  simp only at h
  rw [edge_eq_iff] at h
  rcases h with ⟨_, h⟩ | ⟨h1, h2⟩
  · exact h
  · exact absurd h1.symm hw'.2

lemma card_complete_le (n : ℕ) : (complete n).card ≤ n.choose 2 := by
  classical
  have hc := Finset.card_powersetCard 2 (Finset.univ : Finset (Fin n))
  rw [Finset.card_univ, Fintype.card_fin] at hc
  rw [← hc]
  refine Finset.card_le_card_of_injOn (fun e => ({e.1, e.2} : Finset (Fin n))) ?_ ?_
  · intro e he
    have he' : e.1 < e.2 := by
      simpa [complete] using he
    simp only [Finset.mem_coe, Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt he')⟩
  · intro e he e' he' h
    have he1 : e.1 < e.2 := by simpa [complete] using he
    have he2 : e'.1 < e'.2 := by simpa [complete] using he'
    simp only at h
    have h1 : e.1 ∈ ({e'.1, e'.2} : Finset (Fin n)) := h ▸ Finset.mem_insert_self _ _
    have h2 : e.2 ∈ ({e'.1, e'.2} : Finset (Fin n)) :=
      h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · rw [h1, h2] at he1; exact absurd he1 (lt_irrefl _)
    · exact Prod.ext h1 h2
    · rw [h1, h2] at he1; exact absurd (he1.trans he2) (lt_irrefl _)
    · rw [h1, h2] at he1; exact absurd he1 (lt_irrefl _)


lemma path_inv {n t : ℕ} (p : Fin (t + 1) → Edges n) (h0 : p 0 = complete n)
    (hs : ∀ i : Fin t, transition (p i.castSucc) (p i.succ) ≠ 0) (i : Fin (t + 1)) :
    p i ⊆ complete n ∧ (∀ v, degree (p i) v % 2 = (n - 1) % 2) ∧
      (cycles (p i) = ∅ ∨ (p i).card + 3 * i.val ≤ n.choose 2) := by
  induction i using Fin.induction with
  | zero =>
    rw [h0]
    exact ⟨subset_rfl, fun v => by rw [deg_complete], Or.inr (by simpa using card_complete_le n)⟩
  | succ i ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rcases step (hs i) with ⟨hc, he⟩ | ⟨C, hC, he⟩
    · rw [he]
      exact ⟨h1, h2, Or.inl hc⟩
    · obtain ⟨hCG, -⟩ := cycle_data hC
      rw [he]
      refine ⟨Finset.sdiff_subset.trans h1, fun v => ?_, Or.inr ?_⟩
      · have hd := deg_sdiff hCG v
        obtain ⟨m, hm⟩ := cycle_deg_even hC v
        have hm' : degree C v = m + m := hm
        rw [← h2 v, ← hd, hm']
        omega
      · rcases h3 with h3 | h3
        · rw [h3] at hC; simp at hC
        have hcC := cycle_card hC
        have hcard := Finset.card_sdiff_of_subset hCG
        have hle := Finset.card_le_card hCG
        simp only [Fin.val_succ, Fin.coe_castSucc] at h3 ⊢
        omega

lemma final_props {n : ℕ} (p : Fin (n.choose 2 / 3 + 1) → Edges n)
    (hp : 0 < pathWeight (complete n) p) :
    p (Fin.last _) ⊆ complete n ∧ (∀ v, degree (p (Fin.last _)) v % 2 = (n - 1) % 2) ∧
      cycles (p (Fin.last _)) = ∅ := by
  unfold pathWeight at hp
  split_ifs at hp with h0
  · have hs : ∀ i : Fin (n.choose 2 / 3), transition (p i.castSucc) (p i.succ) ≠ 0 :=
      fun i => Finset.prod_ne_zero_iff.mp hp.ne' i (Finset.mem_univ _)
    obtain ⟨h1, h2, h3⟩ := path_inv p h0 hs (Fin.last _)
    refine ⟨h1, h2, ?_⟩
    rcases h3 with h3 | h3
    · exact h3
    · simp only [Fin.val_last] at h3
      have hsmall : (p (Fin.last _)).card ≤ 2 := by omega
      by_contra hne
      obtain ⟨C, hC⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have := cycle_card hC
      have := Finset.card_le_card (cycle_data hC).1
      omega
  · exact absurd hp (lt_irrefl _)


def SG {n : ℕ} (H : Edges n) : SimpleGraph (Fin n) := SimpleGraph.fromRel (fun a b => edge a b ∈ H)

lemma SG_adj {n : ℕ} (H : Edges n) (a b : Fin n) : (SG H).Adj a b ↔ a ≠ b ∧ edge a b ∈ H := by
  rw [SG, SimpleGraph.fromRel_adj, edge_comm b a, or_self]

lemma reach_iff {n : ℕ} {H : Edges n} (hN : H ⊆ complete n) (a b : Fin n) :
    reachable H a b ↔ (SG H).Reachable a b := by
  rw [SimpleGraph.reachable_iff_reflTransGen]
  constructor
  · intro h
    refine Relation.ReflTransGen.mono (p := (SG H).Adj) (fun u v huv => (SG_adj H u v).mpr ⟨?_, huv⟩) a b h
    rintro rfl
    have := hN huv
    simp [complete, edge] at this
  · intro h
    exact Relation.ReflTransGen.mono (p := fun u v => edge u v ∈ H)
      (fun u v huv => ((SG_adj H u v).mp huv).2) a b h

lemma acyclic_of {n : ℕ} {H : Edges n} (hc : cycles H = ∅) : (SG H).IsAcyclic := by
  classical
  intro v w hw
  have hk := hw.three_le_length
  set k := w.length with hkdef
  let c : Fin k → Fin n := fun i => w.getVert i
  have hinj : Function.Injective c := by
    intro i j h
    have := hw.getVert_injOn' (show (i : ℕ) ∈ {i | i ≤ w.length - 1} by
      simp only [Set.mem_setOf_eq]; omega) (show (j : ℕ) ∈ {i | i ≤ w.length - 1} by
      simp only [Set.mem_setOf_eq]; omega) h
    exact Fin.ext this
  have hadj : ∀ i : Fin k, (SG H).Adj (c i) (c (successor i)) := by
    intro i
    have h1 := w.adj_getVert_succ (show (i : ℕ) < w.length by omega)
    have h2 : c (successor i) = w.getVert (i + 1) := by
      simp only [c]
      rw [succ_val]
      split_ifs with hi
      · rw [hi, hkdef, SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
      · rfl
    rw [h2]
    exact h1
  have hmem : Finset.univ.image (fun i => edge (c i) (c (successor i))) ∈ cycles H := by
    unfold cycles
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_, k, hk, c, hinj, rfl⟩
    intro e he
    rw [Finset.mem_image] at he
    obtain ⟨i, -, rfl⟩ := he
    exact ((SG_adj H _ _).mp (hadj i)).2
  rw [hc] at hmem
  simp at hmem


open Classical in
lemma deg_SG {n : ℕ} {H : Edges n} (hN : H ⊆ complete n) (v : Fin n) :
    degree H v = (SG H).degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  unfold degree
  have : H.filter (fun e => e.1 = v ∨ e.2 = v) =
      (Finset.univ.filter (fun w => (SG H).Adj v w)).image (fun w => edge v w) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, SG_adj]
    constructor
    · rintro ⟨he, h | h⟩
      · have hlt : e.1 < e.2 := by simpa [complete] using hN he
        refine ⟨e.2, ⟨fun h' => ?_, ?_⟩, ?_⟩
        · have h3 : e.1 = e.2 := h.trans h'
          rw [h3] at hlt; exact lt_irrefl _ hlt
        · rw [← h, edge_self_of_lt hlt]; exact he
        · rw [← h]; exact edge_self_of_lt hlt
      · have hlt : e.1 < e.2 := by simpa [complete] using hN he
        refine ⟨e.1, ⟨fun h' => ?_, ?_⟩, ?_⟩
        · have h3 : e.2 = e.1 := h.trans h'
          rw [h3] at hlt; exact lt_irrefl _ hlt
        · rw [← h, edge_comm, edge_self_of_lt hlt]; exact he
        · rw [← h, edge_comm]; exact edge_self_of_lt hlt
    · rintro ⟨w, ⟨_, hw⟩, rfl⟩
      exact ⟨hw, (edge_incident v w v).mpr (Or.inl rfl)⟩
  rw [this, Finset.card_image_of_injOn]
  intro w hw w' hw' h
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, SG_adj] at hw hw'
  simp only at h
  rw [edge_eq_iff] at h
  rcases h with ⟨_, h⟩ | ⟨h1, _⟩
  · exact h
  · exact absurd h1 hw'.1

lemma leaf {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (h : G.IsAcyclic)
    {a b : V} (hab : G.Adj a b) : ∃ u, G.degree u = 1 := by
  classical
  have : Nonempty V := ⟨a⟩
  obtain ⟨u, v, p, hp, hmax⟩ := SimpleGraph.Walk.exists_isPath_forall_isPath_length_le_length G
  have hnil : ¬p.Nil := by
    intro hn
    have h1 := hmax a b (SimpleGraph.Path.singleton hab).1 (SimpleGraph.Path.singleton hab).2
    rw [SimpleGraph.Walk.nil_iff_length_eq.mp hn] at h1
    simp at h1
  refine ⟨u, ?_⟩
  rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj]
  refine ⟨_, p.adj_snd hnil, fun w hadj => ?_⟩
  apply h.eq_snd_of_adj_start hp hadj
  by_contra hw
  have := hmax w v (SimpleGraph.Walk.cons hadj.symm p)
    ((SimpleGraph.Walk.cons_isPath_iff _ _).mpr ⟨hp, hw⟩)
  simp at this

lemma no_edges {n : ℕ} {H : Edges n} (hN : H ⊆ complete n) (hc : cycles H = ∅)
    (hev : ∀ v, degree H v % 2 = 0) : H = ∅ := by
  classical
  by_contra hne
  obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  have hlt : e.1 < e.2 := by simpa [complete] using hN he
  have hadj : (SG H).Adj e.1 e.2 := (SG_adj H _ _).mpr ⟨ne_of_lt hlt, by rw [edge_self_of_lt hlt]; exact he⟩
  obtain ⟨u, hu⟩ := leaf (SG H) (acyclic_of hc) hadj
  have := hev u
  rw [deg_SG hN u] at this
  convert this using 0
  simp [hu]


open Classical in
lemma comp_even {n : ℕ} {H : Edges n} (hN : H ⊆ complete n) (hodd : ∀ v, degree H v % 2 = 1)
    (v : Fin n) : Even (componentSize H v) := by
  let c := (SG H).connectedComponentMk v
  have h1 := SimpleGraph.even_card_odd_degree_vertices c.toSimpleGraph
  have h2 : (Finset.univ.filter fun x => Odd (c.toSimpleGraph.degree x)) = Finset.univ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hsub : (SG H).neighborSet x ⊆ c.supp := by
      intro y hy
      have hx : (SG H).connectedComponentMk x = c := x.2
      show (SG H).connectedComponentMk y = c
      rw [← hx]
      exact SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable hy).symm
    rw [SimpleGraph.ConnectedComponent.toSimpleGraph]
    have hdeg : (SimpleGraph.induce c.supp (SG H)).degree x = (SG H).degree x :=
      SimpleGraph.degree_induce_of_neighborSet_subset hsub
    convert Nat.odd_iff.mpr (hodd x) using 1
    rw [deg_SG hN]
    convert hdeg using 2
    all_goals rfl
  rw [h2, Finset.card_univ] at h1
  have h3 : Fintype.card c = componentSize H v := by
    unfold componentSize
    rw [Fintype.card_subtype]
    congr 1
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change (SG H).connectedComponentMk w = c ↔ _
    rw [SimpleGraph.ConnectedComponent.eq, reach_iff hN]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  rw [← h3]
  convert h1


lemma reach_sup {V : Type*} (G' : SimpleGraph V) (a b u w : V) :
    (G' ⊔ SimpleGraph.edge a b).Reachable u w ↔ G'.Reachable u w ∨
      (G'.Reachable u a ∧ G'.Reachable b w) ∨ (G'.Reachable u b ∧ G'.Reachable a w) := by
  have hle : G' ≤ G' ⊔ SimpleGraph.edge a b := le_sup_left
  have hab : (G' ⊔ SimpleGraph.edge a b).Reachable a b := by
    by_cases h : a = b
    · subst h; rfl
    · exact SimpleGraph.Adj.reachable ((SimpleGraph.sup_adj _ _ _ _).mpr
        (Or.inr ((SimpleGraph.edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl, rfl⟩, h⟩)))
  constructor
  · intro h
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact Or.inl SimpleGraph.Reachable.rfl
    | tail _ hyz ih =>
      rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj] at hyz
      rcases hyz with hyz | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩
      · rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (h1.trans hyz.reachable)
        · exact Or.inr (Or.inl ⟨h1, h2.trans hyz.reachable⟩)
        · exact Or.inr (Or.inr ⟨h1, h2.trans hyz.reachable⟩)
      · rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr (Or.inl ⟨h1, SimpleGraph.Reachable.rfl⟩)
        · exact Or.inl (h1.trans h2.symm)
        · exact Or.inl h1
      · rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr (Or.inr ⟨h1, SimpleGraph.Reachable.rfl⟩)
        · exact Or.inl h1
        · exact Or.inl (h1.trans h2.symm)
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact h.mono hle
    · exact ((h1.mono hle).trans hab).trans (h2.mono hle)
    · exact ((h1.mono hle).trans hab.symm).trans (h2.mono hle)

lemma merge_card {V : Type*} [Fintype V] [DecidableEq V] (G' : SimpleGraph V) {a b : V}
    (hn : ¬ G'.Reachable a b) :
    Nat.card G'.ConnectedComponent = Nat.card (G' ⊔ SimpleGraph.edge a b).ConnectedComponent + 1 := by
  classical
  set G := G' ⊔ SimpleGraph.edge a b
  have hle : G' ≤ G := le_sup_left
  let φ : G'.ConnectedComponent → G.ConnectedComponent :=
    SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE hle)
  have hφ : ∀ x, φ (G'.connectedComponentMk x) = G.connectedComponentMk x := fun x => rfl
  have hb : G'.connectedComponentMk b ∈ (Finset.univ : Finset G'.ConnectedComponent) := Finset.mem_univ _
  have hcard : (Finset.univ.erase (G'.connectedComponentMk b)).card =
      (Finset.univ : Finset G.ConnectedComponent).card := by
    apply Finset.card_bij (fun c _ => φ c)
    · intros; exact Finset.mem_univ _
    · intro c1 hc1 c2 hc2 h
      induction c1 using SimpleGraph.ConnectedComponent.ind with | h x => ?_
      induction c2 using SimpleGraph.ConnectedComponent.ind with | h y => ?_
      rw [Finset.mem_erase] at hc1 hc2
      rw [hφ, hφ, SimpleGraph.ConnectedComponent.eq, reach_sup] at h
      rcases h with h | ⟨_, h2⟩ | ⟨h1, _⟩
      · exact SimpleGraph.ConnectedComponent.eq.mpr h
      · exact absurd (SimpleGraph.ConnectedComponent.eq.mpr h2.symm) hc2.1
      · exact absurd (SimpleGraph.ConnectedComponent.eq.mpr h1) hc1.1
    · intro d _
      induction d using SimpleGraph.ConnectedComponent.ind with | h x => ?_
      by_cases hx : G'.connectedComponentMk x = G'.connectedComponentMk b
      · refine ⟨G'.connectedComponentMk a, ?_, ?_⟩
        · rw [Finset.mem_erase]
          exact ⟨fun h => hn (SimpleGraph.ConnectedComponent.eq.mp h), Finset.mem_univ _⟩
        · rw [hφ, SimpleGraph.ConnectedComponent.eq, reach_sup]
          right; left
          exact ⟨SimpleGraph.Reachable.rfl, (SimpleGraph.ConnectedComponent.eq.mp hx).symm⟩
      · exact ⟨G'.connectedComponentMk x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩, rfl⟩
  rw [Finset.card_erase_of_mem hb, Finset.card_univ, Finset.card_univ] at hcard
  have hpos : 0 < Fintype.card G'.ConnectedComponent := Fintype.card_pos_iff.mpr ⟨G'.connectedComponentMk a⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  omega


lemma forest_count {V : Type*} [Fintype V] [DecidableEq V] : ∀ (k : ℕ) (G : SimpleGraph V),
    Nat.card G.edgeSet = k → G.IsAcyclic → Nat.card G.ConnectedComponent + k = Nat.card V := by
  intro k
  induction k with
  | zero =>
    intro G hk _
    have hemp : IsEmpty G.edgeSet := by
      rcases Nat.card_eq_zero.mp hk with h | h
      · exact h
      · exact absurd h (not_infinite_iff_finite.mpr inferInstance)
    have hnoadj : ∀ u w, ¬ G.Adj u w := fun u w h => hemp.false ⟨s(u, w), h⟩
    rw [add_zero]
    refine (Nat.card_eq_of_bijective (G.connectedComponentMk) ⟨?_, ?_⟩).symm
    · intro u w h
      have h' := (SimpleGraph.reachable_iff_reflTransGen u w).mp (SimpleGraph.ConnectedComponent.eq.mp h)
      induction h' with
      | refl => rfl
      | tail _ hyz _ => exact absurd hyz (hnoadj _ _)
    · intro c
      exact SimpleGraph.ConnectedComponent.ind (β := fun c => ∃ v, G.connectedComponentMk v = c)
        (fun v => ⟨v, rfl⟩) c
  | succ k ih =>
    intro G hk hG
    have hne : Nonempty G.edgeSet := (Nat.card_pos_iff.mp (by omega)).1
    obtain ⟨⟨e, he⟩⟩ := hne
    induction e using Sym2.ind with | h a b => ?_
    have hadj : G.Adj a b := he
    have hbr : ¬ (G.deleteEdges {s(a, b)}).Reachable a b :=
      SimpleGraph.isBridge_iff.mp (SimpleGraph.isAcyclic_iff_forall_isBridge.mp hG he)
    have hsup : G.deleteEdges {s(a, b)} ⊔ SimpleGraph.edge a b = G := by
      ext u w
      rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj, SimpleGraph.deleteEdges_adj]
      constructor
      · rintro (⟨h, _⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩)
        · exact h
        · exact hadj
        · exact hadj.symm
      · intro h
        by_cases hm : s(u, w) ∈ ({s(a, b)} : Set (Sym2 V))
        · right
          refine ⟨?_, h.ne⟩
          rw [Set.mem_singleton_iff, Sym2.eq_iff] at hm
          exact hm
        · left
          exact ⟨h, hm⟩
    have hcard' : Nat.card (G.deleteEdges {s(a, b)}).edgeSet = k := by
      rw [SimpleGraph.edgeSet_deleteEdges, Nat.card_coe_set_eq, Set.ncard_diff_singleton_of_mem he,
        ← Nat.card_coe_set_eq, hk]
      rfl
    have h1 := ih _ hcard' (hG.anti (SimpleGraph.deleteEdges_le _))
    have h2 := merge_card (G.deleteEdges {s(a, b)}) hbr
    rw [hsup] at h2
    omega


open Classical in
lemma comp_card {n : ℕ} {H : Edges n} (hN : H ⊆ complete n) :
    components H = Nat.card (SG H).ConnectedComponent := by
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  unfold components
  apply Finset.card_bij (fun v _ => (SG H).connectedComponentMk v)
  · intros; exact Finset.mem_univ _
  · intro a ha b hb hab
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have hr := SimpleGraph.ConnectedComponent.eq.mp hab
    exact le_antisymm (ha b ((reach_iff hN a b).mpr hr)) (hb a ((reach_iff hN b a).mpr hr.symm))
  · intro c _
    induction c using SimpleGraph.ConnectedComponent.ind with | h v => ?_
    let S := Finset.univ.filter (fun w => (SG H).Reachable v w)
    have hS : S.Nonempty := ⟨v, by simp [S]⟩
    have hm := Finset.min'_mem S hS
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    refine ⟨S.min' hS, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro w hw
      apply Finset.min'_le
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hm.trans ((reach_iff hN _ _).mp hw)
    · exact SimpleGraph.ConnectedComponent.eq.mpr hm.symm

lemma edge_card {n : ℕ} {H : Edges n} (hN : H ⊆ complete n) : Nat.card (SG H).edgeSet = H.card := by
  classical
  have hlt : ∀ e ∈ H, e.1 < e.2 := fun e he => by simpa [complete] using hN he
  have : (SG H).edgeSet = ((H.image (fun e => s(e.1, e.2)) : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))) := by
    ext x
    induction x using Sym2.ind with | h x y => ?_
    rw [SimpleGraph.mem_edgeSet, SG_adj, Finset.coe_image, Set.mem_image]
    constructor
    · rintro ⟨hxy, hmem⟩
      refine ⟨edge x y, hmem, ?_⟩
      simp only [edge]
      rcases le_total x y with h | h
      · rw [min_eq_left h, max_eq_right h]
      · rw [min_eq_right h, max_eq_left h, Sym2.eq_swap]
    · rintro ⟨e, he, hes⟩
      have h0 := hlt e he
      rw [Sym2.eq_iff] at hes
      rcases hes with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · subst h1; subst h2
        exact ⟨ne_of_lt h0, by rw [edge_self_of_lt h0]; exact he⟩
      · subst h1; subst h2
        exact ⟨ne_of_gt h0, by rw [edge_comm, edge_self_of_lt h0]; exact he⟩
  rw [this, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_image_of_injOn]
  intro e he e' he' h
  have h0 := hlt e he
  have h0' := hlt e' he'
  simp only at h
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Prod.ext h1 h2
  · rw [h1, h2] at h0
    exact absurd (h0.trans h0') (lt_irrefl _)


end OMA.S_mo_160481

open OMA.S_mo_160481

theorem OMA.solution : type_of% @OMA.S_mo_160481.main := by
  refine ⟨fun n t stat => part1 stat t (complete n), ?_⟩
  intro n p t H hp
  simp only [H, t] at hp ⊢
  obtain ⟨hN, hdeg, hcyc⟩ := final_props p hp
  refine ⟨hcyc, hdeg, ?_, ?_, ?_⟩
  · rw [comp_card hN]
    have := forest_count _ _ (edge_card hN) (acyclic_of hcyc)
    rw [Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin] at this
    omega
  · intro hodd
    apply no_edges hN hcyc
    intro v
    rw [hdeg v]
    obtain ⟨m, rfl⟩ := hodd
    omega
  · intro heven v
    apply comp_even hN
    intro w
    rw [hdeg w]
    have := w.isLt
    obtain ⟨m, rfl⟩ := heven
    omega
