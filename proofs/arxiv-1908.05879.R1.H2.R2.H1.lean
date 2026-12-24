-- Credit: @GusEllerm
import OMAReductions.R_arxiv_1908_05879_R1_H2_R2

noncomputable section

namespace OMA.TreePathCoverProof

open SimpleGraph Finset
open scoped Classical

section TreeBasic

variable {V : Type} {G : SimpleGraph V}

private def treePath (hG : G.IsTree) (u v : V) : G.Walk u v :=
  (hG.existsUnique_path u v).choose

private lemma treePath_isPath (hG : G.IsTree) (u v : V) : (treePath hG u v).IsPath :=
  (hG.existsUnique_path u v).choose_spec.1

private lemma path_eq_treePath (hG : G.IsTree) {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    p = treePath hG u v :=
  (hG.existsUnique_path u v).choose_spec.2 p hp

private lemma dist_eq_length_of_isPath (hG : G.IsTree) {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) : G.dist u v = p.length := by
  have hle : G.dist u v ≤ p.length := G.dist_le p
  obtain ⟨q, hq⟩ := hG.connected.exists_walk_length_eq_dist u v
  have hqp : q.bypass = p := by
    have h1 : (⟨q.bypass, q.bypass_isPath⟩ : G.Path u v) = ⟨p, hp⟩ :=
      (hG.isAcyclic.subsingleton_path u v).elim _ _
    exact congrArg Subtype.val h1
  have hge : p.length ≤ G.dist u v := by
    calc p.length = q.bypass.length := by rw [hqp]
      _ ≤ q.length := q.length_bypass_le_length
      _ = G.dist u v := hq
  omega

private lemma dist_eq_add_of_mem_support (hG : G.IsTree) {u v w : V} {p : G.Walk u v}
    (hp : p.IsPath) (hw : w ∈ p.support) :
    G.dist u v = G.dist u w + G.dist w v := by
  have htake : (p.takeUntil w hw).IsPath := hp.takeUntil hw
  have hdrop : (p.dropUntil w hw).IsPath := hp.dropUntil hw
  rw [dist_eq_length_of_isPath hG hp, dist_eq_length_of_isPath hG htake,
    dist_eq_length_of_isPath hG hdrop]
  have hspec := congrArg Walk.length (p.take_spec hw)
  rw [Walk.length_append] at hspec
  exact hspec.symm

private lemma isPath_append_of_inter_eq {u v w : V}
    {p : G.Walk u v} {q : G.Walk v w} (hp : p.IsPath) (hq : q.IsPath)
    (hinter : ∀ z, z ∈ p.support → z ∈ q.support → z = v) :
    (p.append q).IsPath := by
  rw [Walk.isPath_def, Walk.support_append]
  have hndp : p.support.Nodup := hp.support_nodup
  have hndq : q.support.Nodup := hq.support_nodup
  have hndtail : q.support.tail.Nodup := hndq.tail
  have hqcons : q.support = v :: q.support.tail := by
    cases q <;> simp
  have hvnt : v ∉ q.support.tail := by
    rw [hqcons] at hndq
    exact (List.nodup_cons.mp hndq).1
  have hsub : ∀ z ∈ q.support.tail, z ∈ q.support := by
    intro z hz
    rw [hqcons]
    exact List.mem_cons_of_mem v hz
  refine List.nodup_append.mpr ⟨hndp, hndtail, ?_⟩
  intro a ha b hb hab
  subst hab
  have heq : a = v := hinter a ha (hsub a hb)
  exact hvnt (heq ▸ hb)

private lemma getVert_injOn {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length)
    (heq : p.getVert i = p.getVert j) : i = j := by
  have hlen : p.support.length = p.length + 1 := Walk.length_support p
  have hi' : i < p.support.length := by omega
  have hj' : j < p.support.length := by omega
  rw [Walk.getVert_eq_support_getElem p hi, Walk.getVert_eq_support_getElem p hj] at heq
  exact (List.Nodup.getElem_inj_iff hp.support_nodup).mp heq

private lemma dist_start_getVert (hG : G.IsTree) {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) {i : ℕ} (hi : i ≤ p.length) :
    G.dist u (p.getVert i) = i := by
  have hmem : p.getVert i ∈ p.support := Walk.getVert_mem_support p i
  have htake : (p.takeUntil (p.getVert i) hmem).IsPath := hp.takeUntil hmem
  rw [dist_eq_length_of_isPath hG htake]
  have hlenle : (p.takeUntil (p.getVert i) hmem).length ≤ p.length :=
    Walk.length_takeUntil_le_length p hmem
  have hgv := Walk.getVert_length_takeUntil hmem
  exact getVert_injOn hp hlenle hi hgv

private lemma getVert_mem_takeUntil_of_le {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    p.getVert i ∈ (p.takeUntil (p.getVert j) (Walk.getVert_mem_support p j)).support := by
  have hmemj : p.getVert j ∈ p.support := Walk.getVert_mem_support p j
  have hlen : (p.takeUntil (p.getVert j) hmemj).length = j := by
    have hle : (p.takeUntil (p.getVert j) hmemj).length ≤ p.length :=
      Walk.length_takeUntil_le_length p hmemj
    exact getVert_injOn hp hle hj (Walk.getVert_length_takeUntil hmemj)
  have hi' : i ≤ (p.takeUntil (p.getVert j) hmemj).length := by omega
  have hgv := Walk.getVert_takeUntil hmemj hi'
  rw [← hgv]
  exact Walk.getVert_mem_support _ i

private lemma dist_getVert_getVert (hG : G.IsTree) {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length) :
    G.dist (p.getVert i) (p.getVert j) = if i ≤ j then j - i else i - j := by
  split_ifs with hij
  · have hmemj : p.getVert j ∈ p.support := Walk.getVert_mem_support p j
    have htake : (p.takeUntil (p.getVert j) hmemj).IsPath := hp.takeUntil hmemj
    have hmemi : p.getVert i ∈ (p.takeUntil (p.getVert j) hmemj).support :=
      getVert_mem_takeUntil_of_le hp hij hj
    have hadd := dist_eq_add_of_mem_support hG htake hmemi
    rw [dist_start_getVert hG hp hj, dist_start_getVert hG hp hi] at hadd
    omega
  · have hji : j ≤ i := by omega
    have hmemi : p.getVert i ∈ p.support := Walk.getVert_mem_support p i
    have htake : (p.takeUntil (p.getVert i) hmemi).IsPath := hp.takeUntil hmemi
    have hmemj : p.getVert j ∈ (p.takeUntil (p.getVert i) hmemi).support :=
      getVert_mem_takeUntil_of_le hp hji hi
    have hadd := dist_eq_add_of_mem_support hG htake hmemj
    rw [dist_start_getVert hG hp hi, dist_start_getVert hG hp hj, G.dist_comm] at hadd
    omega

private lemma support_treePath_subset_of_mem (hG : G.IsTree) {u v a b : V}
    {p : G.Walk u v} (hp : p.IsPath) (ha : a ∈ p.support) (hb : b ∈ p.support) :
    ∀ z ∈ (treePath hG a b).support, z ∈ p.support := by
  obtain ⟨ia, hia, rfl⟩ : ∃ ia ≤ p.length, p.getVert ia = a := by
    refine ⟨p.support.idxOf a, ?_, Walk.getVert_support_idxOf p ha⟩
    have hlt := List.idxOf_lt_length_of_mem ha
    have hlen := Walk.length_support p
    omega
  obtain ⟨ib, hib, rfl⟩ : ∃ ib ≤ p.length, p.getVert ib = b := by
    refine ⟨p.support.idxOf b, ?_, Walk.getVert_support_idxOf p hb⟩
    have hlt := List.idxOf_lt_length_of_mem hb
    have hlen := Walk.length_support p
    omega
  by_cases hle : ia ≤ ib
  · let q1 := p.takeUntil (p.getVert ib) hb
    have hmem : p.getVert ia ∈ q1.support := getVert_mem_takeUntil_of_le hp hle hib
    let q2 := q1.dropUntil (p.getVert ia) hmem
    have hq2 : q2.IsPath := (hp.takeUntil hb).dropUntil hmem
    have heq : treePath hG (p.getVert ia) (p.getVert ib) = q2 :=
      (path_eq_treePath hG hq2).symm
    rw [heq]
    intro z hz
    exact Walk.support_takeUntil_subset_support p hb
      (Walk.support_dropUntil_subset_support q1 hmem hz)
  · have hle' : ib ≤ ia := by omega
    let q1 := p.takeUntil (p.getVert ia) ha
    have hmem : p.getVert ib ∈ q1.support := getVert_mem_takeUntil_of_le hp hle' hia
    let q2 := (q1.dropUntil (p.getVert ib) hmem).reverse
    have hq2 : q2.IsPath := ((hp.takeUntil ha).dropUntil hmem).reverse
    have heq : treePath hG (p.getVert ia) (p.getVert ib) = q2 :=
      (path_eq_treePath hG hq2).symm
    rw [heq]
    intro z hz
    rw [Walk.support_reverse, List.mem_reverse] at hz
    exact Walk.support_takeUntil_subset_support p ha
      (Walk.support_dropUntil_subset_support q1 hmem hz)

private lemma adj_getVert_succ {u v : V} {p : G.Walk u v} {i : ℕ} (hi : i < p.length) :
    G.Adj (p.getVert i) (p.getVert (i + 1)) := by
  induction p generalizing i with
  | nil => simp at hi
  | cons hadj p' ih =>
    cases i with
    | zero =>
      simp only [Walk.getVert_zero, Walk.getVert_cons_succ]
      exact hadj
    | succ i' =>
      simp only [Walk.getVert_cons_succ]
      exact ih (by simp at hi; omega)

private lemma mem_support_takeUntil_iff {u v w z : V} {p : G.Walk u v} (hp : p.IsPath)
    (hw : w ∈ p.support) (hz : z ∈ p.support) :
    z ∈ (p.takeUntil w hw).support ↔ p.support.idxOf z ≤ p.support.idxOf w := by
  have hlen : (p.takeUntil w hw).length = p.support.idxOf w := by
    have hle : (p.takeUntil w hw).length ≤ p.length := Walk.length_takeUntil_le_length p hw
    have hlt : p.support.idxOf w ≤ p.length := by
      have := List.idxOf_lt_length_of_mem hw
      have := Walk.length_support p
      omega
    exact getVert_injOn hp hle hlt
      ((Walk.getVert_length_takeUntil hw).trans (Walk.getVert_support_idxOf p hw).symm)
  have hiz : p.support.idxOf z ≤ p.length := by
    have := List.idxOf_lt_length_of_mem hz
    have := Walk.length_support p
    omega
  constructor
  · intro hz'
    obtain ⟨j, hj, hjz⟩ : ∃ j ≤ (p.takeUntil w hw).length, (p.takeUntil w hw).getVert j = z := by
      refine ⟨(p.takeUntil w hw).support.idxOf z, ?_, Walk.getVert_support_idxOf _ hz'⟩
      have := List.idxOf_lt_length_of_mem hz'
      have := Walk.length_support (p.takeUntil w hw)
      omega
    have hgv := Walk.getVert_takeUntil hw hj
    rw [hjz] at hgv
    have heq : j = p.support.idxOf z :=
      getVert_injOn hp (hj.trans (Walk.length_takeUntil_le_length p hw)) hiz
        (hgv.symm.trans (Walk.getVert_support_idxOf p hz).symm)
    omega
  · intro hle
    have hle' : p.support.idxOf z ≤ (p.takeUntil w hw).length := by omega
    have hgv := Walk.getVert_takeUntil hw hle'
    rw [Walk.getVert_support_idxOf p hz] at hgv
    rw [← hgv]
    exact Walk.getVert_mem_support _ (p.support.idxOf z)

private lemma mem_support_dropUntil_iff {u v w z : V} {p : G.Walk u v} (hp : p.IsPath)
    (hw : w ∈ p.support) (hz : z ∈ p.support) :
    z ∈ (p.dropUntil w hw).support ↔ p.support.idxOf w ≤ p.support.idxOf z := by
  by_cases hzw : z = w
  · subst hzw
    simp [Walk.start_mem_support]
  · have htake_drop := congrArg Walk.support (p.take_spec hw)
    rw [Walk.support_append] at htake_drop
    have hdcons : (p.dropUntil w hw).support = w :: (p.dropUntil w hw).support.tail := by
      cases p.dropUntil w hw <;> simp
    have hztail : z ∈ (p.dropUntil w hw).support ↔ z ∈ (p.dropUntil w hw).support.tail := by
      rw [hdcons, List.mem_cons]
      simp [hzw]
    have hmem_or : z ∈ (p.takeUntil w hw).support ∨ z ∈ (p.dropUntil w hw).support.tail := by
      rw [← htake_drop] at hz
      exact List.mem_append.mp hz
    have hnot_both : ¬ (z ∈ (p.takeUntil w hw).support ∧ z ∈ (p.dropUntil w hw).support.tail) := by
      rintro ⟨h1, h2⟩
      have hnd := hp.support_nodup
      rw [← htake_drop] at hnd
      exact (List.nodup_append.mp hnd).2.2 z h1 z h2 rfl
    have hlt_ne : p.support.idxOf z ≠ p.support.idxOf w := by
      intro heq
      have h1 := Walk.getVert_support_idxOf p hz
      have h2 := Walk.getVert_support_idxOf p hw
      rw [heq] at h1
      exact hzw (h1.symm.trans h2)
    have htiff := mem_support_takeUntil_iff hp hw hz
    rw [hztail]
    constructor
    · intro hd
      have hnt : z ∉ (p.takeUntil w hw).support := fun ht => hnot_both ⟨ht, hd⟩
      have : ¬ p.support.idxOf z ≤ p.support.idxOf w := fun h => hnt (htiff.mpr h)
      omega
    · intro hle
      have hnt : z ∉ (p.takeUntil w hw).support := fun ht => by
        have := htiff.mp ht
        omega
      exact hmem_or.resolve_left hnt

end TreeBasic

section TreeFinite

variable {V : Type} [Fintype V] {G : SimpleGraph V}

private lemma exists_projection_on_deg2_path (hG : G.IsTree) {a b : V} {q : G.Walk a b}
    (hq : q.IsPath)
    (hdeg2 : ∀ i : ℕ, 0 < i → i < q.length → G.degree (q.getVert i) = 2)
    (x : V) :
    ∃ (idx : ℕ) (dx : ℕ), idx ≤ q.length ∧
      (dx = 0 ∨ idx = 0 ∨ idx = q.length) ∧
      ∀ j : ℕ, j ≤ q.length →
        G.dist x (q.getVert j) = dx + (if j ≤ idx then idx - j else j - idx) := by
  have hne : (Finset.univ : Finset (Fin (q.length + 1))).Nonempty :=
    ⟨⟨0, Nat.succ_pos _⟩, Finset.mem_univ _⟩
  obtain ⟨m, _, hm⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin (q.length + 1)))
    (fun i => G.dist x (q.getVert i.val)) hne
  have hmle : m.val ≤ q.length := Nat.lt_succ_iff.mp m.isLt
  let v := q.getVert m.val
  let px := treePath hG x v
  have hpx : px.IsPath := treePath_isPath hG x v
  have hinter : ∀ z, z ∈ px.support → z ∈ q.support → z = v := by
    intro z hzpx hzq
    have hadd := dist_eq_add_of_mem_support hG hpx hzpx
    obtain ⟨iz, hiz, rfl⟩ : ∃ iz ≤ q.length, q.getVert iz = z := by
      refine ⟨q.support.idxOf z, ?_, Walk.getVert_support_idxOf q hzq⟩
      have hlt := List.idxOf_lt_length_of_mem hzq
      have hlen := Walk.length_support q
      omega
    have hmin : G.dist x v ≤ G.dist x (q.getVert iz) :=
      hm ⟨iz, Nat.lt_succ_of_le hiz⟩ (Finset.mem_univ _)
    have h0 : G.dist (q.getVert iz) v = 0 := by omega
    exact (hG.connected.dist_eq_zero_iff).mp h0
  refine ⟨m.val, G.dist x v, hmle, ?_, ?_⟩
  · by_cases hdx : G.dist x v = 0
    · exact Or.inl hdx
    · by_cases hm0 : m.val = 0
      · exact Or.inr (Or.inl hm0)
      · by_cases hmk : m.val = q.length
        · exact Or.inr (Or.inr hmk)
        · exfalso
          have hpos : 0 < m.val := by omega
          have hlt : m.val < q.length := by omega
          have hd2 : G.degree v = 2 := hdeg2 m.val hpos hlt
          let u1 := q.getVert (m.val - 1)
          let u2 := q.getVert (m.val + 1)
          have hadj1 : G.Adj v u1 := by
            have h := adj_getVert_succ (p := q) (i := m.val - 1) (by omega)
            have he : m.val - 1 + 1 = m.val := by omega
            rw [he] at h
            exact h.symm
          have hadj2 : G.Adj v u2 := adj_getVert_succ (p := q) (i := m.val) hlt
          have hlen_rev : 0 < px.reverse.length := by
            rw [Walk.length_reverse, ← dist_eq_length_of_isPath hG hpx]
            omega
          let u3 := px.reverse.getVert 1
          have hadj3 : G.Adj v u3 := by
            have h := adj_getVert_succ (p := px.reverse) (i := 0) hlen_rev
            simpa [u3] using h
          have hu3_mem : u3 ∈ px.support := by
            have hmem1 : u3 ∈ px.reverse.support := Walk.getVert_mem_support px.reverse 1
            rwa [Walk.support_reverse, List.mem_reverse] at hmem1
          have hu3_ne_v : u3 ≠ v := hadj3.ne.symm
          have hu3_not_q : u3 ∉ q.support := fun hzq => hu3_ne_v (hinter u3 hu3_mem hzq)
          have hu1_q : u1 ∈ q.support := Walk.getVert_mem_support q (m.val - 1)
          have hu2_q : u2 ∈ q.support := Walk.getVert_mem_support q (m.val + 1)
          have h12 : u1 ≠ u2 := fun h => by
            have heq := getVert_injOn hq (by omega) (by omega) h
            omega
          have h13 : u1 ≠ u3 := fun h => hu3_not_q (h ▸ hu1_q)
          have h23 : u2 ≠ u3 := fun h => hu3_not_q (h ▸ hu2_q)
          have hsub : ({u1, u2, u3} : Finset V) ⊆ G.neighborFinset v := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rw [SimpleGraph.mem_neighborFinset]
            rcases hz with rfl | rfl | rfl
            · exact hadj1
            · exact hadj2
            · exact hadj3
          have hcard3 : ({u1, u2, u3} : Finset V).card = 3 := by
            simp [h12, h13, h23]
          have hle3 : 3 ≤ G.degree v := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hcard3]
            exact Finset.card_le_card hsub
          omega
  · intro j hj
    let qvj := treePath hG v (q.getVert j)
    have hqvj : qvj.IsPath := treePath_isPath hG v (q.getVert j)
    have hsub : ∀ z ∈ qvj.support, z ∈ q.support :=
      support_treePath_subset_of_mem hG hq (Walk.getVert_mem_support q m.val)
        (Walk.getVert_mem_support q j)
    have hinter' : ∀ z, z ∈ px.support → z ∈ qvj.support → z = v :=
      fun z hz1 hz2 => hinter z hz1 (hsub z hz2)
    have happ : (px.append qvj).IsPath := isPath_append_of_inter_eq hpx hqvj hinter'
    rw [dist_eq_length_of_isPath hG happ, Walk.length_append,
      ← dist_eq_length_of_isPath hG hpx, ← dist_eq_length_of_isPath hG hqvj,
      dist_getVert_getVert hG hq hmle hj]
    split_ifs <;> omega

private lemma abs_sub_lt_max_of_between {a j1 j2 j3 : ℕ} (h1 : j1 < j2) (h2 : j2 < j3) :
    (if j2 ≤ a then a - j2 else j2 - a) <
      max (if j1 ≤ a then a - j1 else j1 - a) (if j3 ≤ a then a - j3 else j3 - a) := by
  split_ifs <;> omega

private lemma max_triple_ne {ax dx ay dy d j1 j2 j3 : ℕ}
    (h12 : j1 < j2) (h23 : j2 < j3)
    (e1 : max (dx + if j1 ≤ ax then ax - j1 else j1 - ax)
              (dy + if j1 ≤ ay then ay - j1 else j1 - ay) = d)
    (e2 : max (dx + if j2 ≤ ax then ax - j2 else j2 - ax)
              (dy + if j2 ≤ ay then ay - j2 else j2 - ay) = d)
    (e3 : max (dx + if j3 ≤ ax then ax - j3 else j3 - ax)
              (dy + if j3 ≤ ay then ay - j3 else j3 - ay) = d) : False := by
  have hx := abs_sub_lt_max_of_between (a := ax) h12 h23
  have hy := abs_sub_lt_max_of_between (a := ay) h12 h23
  omega

private lemma deg2_path_distance_props (hG : G.IsTree) {a b : V} {q : G.Walk a b}
    (hq : q.IsPath)
    (hdeg2 : ∀ i : ℕ, 0 < i → i < q.length → G.degree (q.getVert i) = 2)
    (x y : V) (hne : ∃ w ∈ q.support.toFinset, G.dist x w ≠ G.dist y w) :
    (q.support.toFinset.filter fun w => G.dist x w = G.dist y w).card ≤ 1 ∧
    ∀ d : ℕ, (q.support.toFinset.filter fun w => max (G.dist x w) (G.dist y w) = d).card ≤ 2 := by
  obtain ⟨ax, dx, hax, hcx, hfx⟩ := exists_projection_on_deg2_path hG hq hdeg2 x
  obtain ⟨ay, dy, hay, hcy, hfy⟩ := exists_projection_on_deg2_path hG hq hdeg2 y
  have hmem_idx : ∀ w ∈ q.support.toFinset, ∃ j ≤ q.length, q.getVert j = w := by
    intro w hw
    have hw' : w ∈ q.support := List.mem_toFinset.mp hw
    refine ⟨q.support.idxOf w, ?_, Walk.getVert_support_idxOf q hw'⟩
    have hlt := List.idxOf_lt_length_of_mem hw'
    have hlen := Walk.length_support q
    omega
  constructor
  · rw [Finset.card_le_one]
    intro w1 hw1 w2 hw2
    simp only [Finset.mem_filter] at hw1 hw2
    obtain ⟨w0, hw0, hne0⟩ := hne
    obtain ⟨j0, hj0, rfl⟩ := hmem_idx w0 hw0
    obtain ⟨j1, hj1, rfl⟩ := hmem_idx w1 hw1.1
    obtain ⟨j2, hj2, rfl⟩ := hmem_idx w2 hw2.1
    have h0 := hne0
    have h1 := hw1.2
    have h2 := hw2.2
    rw [hfx j0 hj0, hfy j0 hj0] at h0
    rw [hfx j1 hj1, hfy j1 hj1] at h1
    rw [hfx j2 hj2, hfy j2 hj2] at h2
    have heqj : j1 = j2 := by
      rcases hcx with rfl | rfl | rfl <;> rcases hcy with rfl | rfl | rfl <;>
        split_ifs at h0 h1 h2 <;> omega
    rw [heqj]
  · intro d
    by_contra hgt
    push Not at hgt
    have h3 : 3 ≤ (q.support.toFinset.filter fun w => max (G.dist x w) (G.dist y w) = d).card :=
      hgt
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq h3
    obtain ⟨w1, w2, w3, h12, h13, h23, hSeq⟩ := Finset.card_eq_three.mp hScard
    have hw1 : w1 ∈ q.support.toFinset.filter (fun w => max (G.dist x w) (G.dist y w) = d) :=
      hSsub (by simp [hSeq])
    have hw2 : w2 ∈ q.support.toFinset.filter (fun w => max (G.dist x w) (G.dist y w) = d) :=
      hSsub (by simp [hSeq])
    have hw3 : w3 ∈ q.support.toFinset.filter (fun w => max (G.dist x w) (G.dist y w) = d) :=
      hSsub (by simp [hSeq])
    simp only [Finset.mem_filter] at hw1 hw2 hw3
    obtain ⟨j1, hj1, rfl⟩ := hmem_idx w1 hw1.1
    obtain ⟨j2, hj2, rfl⟩ := hmem_idx w2 hw2.1
    obtain ⟨j3, hj3, rfl⟩ := hmem_idx w3 hw3.1
    have hj12 : j1 ≠ j2 := fun h => h12 (by rw [h])
    have hj13 : j1 ≠ j3 := fun h => h13 (by rw [h])
    have hj23 : j2 ≠ j3 := fun h => h23 (by rw [h])
    have e1 := hw1.2
    have e2 := hw2.2
    have e3 := hw3.2
    rw [hfx j1 hj1, hfy j1 hj1] at e1
    rw [hfx j2 hj2, hfy j2 hj2] at e2
    rw [hfx j3 hj3, hfy j3 hj3] at e3
    rcases lt_or_gt_of_ne hj12 with h1 | h1 <;>
      rcases lt_or_gt_of_ne hj23 with h2 | h2 <;>
      rcases lt_or_gt_of_ne hj13 with h3 | h3
    · exact max_triple_ne h1 h2 e1 e2 e3
    · omega
    · exact max_triple_ne h3 h2 e1 e3 e2
    · exact max_triple_ne h3 h1 e3 e1 e2
    · exact max_triple_ne h1 h3 e2 e1 e3
    · exact max_triple_ne h2 h3 e2 e3 e1
    · omega
    · exact max_triple_ne h2 h1 e3 e2 e1

private lemma degree_pos_of_isTree (hG : G.IsTree) (hcard : 1 < Fintype.card V) (v : V) :
    1 ≤ G.degree v := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hcard
  obtain ⟨w, hw⟩ := exists_ne v
  let p := treePath hG v w
  have hlen : 0 < p.length := by
    rw [← dist_eq_length_of_isPath hG (treePath_isPath hG v w)]
    exact Nat.pos_of_ne_zero fun h0 => hw ((hG.connected.dist_eq_zero_iff).mp h0).symm
  have hadj : G.Adj v (p.getVert 1) := by
    simpa using adj_getVert_succ (p := p) (i := 0) hlen
  have hmem : p.getVert 1 ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v _).mpr hadj
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨_, hmem⟩

private lemma branch_add_two_le_leaves (hG : G.IsTree) (hcard : 1 < Fintype.card V) :
    (Finset.univ.filter fun v : V => 3 ≤ G.degree v).card + 2 ≤
      (Finset.univ.filter fun v : V => G.degree v = 1).card := by
  let L := Finset.univ.filter fun v : V => G.degree v = 1
  let D2 := Finset.univ.filter fun v : V => G.degree v = 2
  let B := Finset.univ.filter fun v : V => 3 ≤ G.degree v
  have hsum_deg : ∑ v : V, G.degree v = 2 * G.edgeFinset.card :=
    SimpleGraph.sum_degrees_eq_twice_card_edges G
  have hedge : G.edgeFinset.card + 1 = Fintype.card V := hG.card_edgeFinset
  have hpart : ∀ v : V, G.degree v = 1 ∨ G.degree v = 2 ∨ 3 ≤ G.degree v := by
    intro v
    have hpos := degree_pos_of_isTree hG hcard v
    omega
  have hdisj1 : Disjoint L D2 := Finset.disjoint_filter.mpr fun v _ h1 h2 => by omega
  have hdisj2 : Disjoint (L ∪ D2) B := by
    rw [Finset.disjoint_left]
    intro v hv hB
    simp only [L, D2, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hv hB
    omega
  have hunion : L ∪ D2 ∪ B = Finset.univ := by
    ext v
    simp only [L, D2, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases hpart v with h1 | h2 | h3
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · exact Or.inr h3
  have hcard_eq : Fintype.card V = L.card + D2.card + B.card := by
    rw [← Finset.card_univ, ← hunion, Finset.card_union_of_disjoint hdisj2,
      Finset.card_union_of_disjoint hdisj1]
  have hsum_split : ∑ v : V, G.degree v =
      (∑ v ∈ L, G.degree v) + (∑ v ∈ D2, G.degree v) + (∑ v ∈ B, G.degree v) := by
    rw [← hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
  have hLsum : ∑ v ∈ L, G.degree v = L.card := by
    calc ∑ v ∈ L, G.degree v = ∑ _v ∈ L, 1 :=
          Finset.sum_congr rfl fun v hv => (Finset.mem_filter.mp hv).2
      _ = L.card := by simp
  have hD2sum : ∑ v ∈ D2, G.degree v = 2 * D2.card := by
    calc ∑ v ∈ D2, G.degree v = ∑ _v ∈ D2, 2 :=
          Finset.sum_congr rfl fun v hv => (Finset.mem_filter.mp hv).2
      _ = 2 * D2.card := by simp [mul_comm]
  have hBsum : 3 * B.card ≤ ∑ v ∈ B, G.degree v := by
    calc 3 * B.card = ∑ _v ∈ B, 3 := by simp [mul_comm]
      _ ≤ ∑ v ∈ B, G.degree v :=
          Finset.sum_le_sum fun v hv => (Finset.mem_filter.mp hv).2
  change B.card + 2 ≤ L.card
  omega

private lemma leaves_card_eq_ncard :
    (Finset.univ.filter fun v : V => G.degree v = 1).card =
      {v : V | (G.neighborSet v).ncard = 1}.ncard := by
  have hset : ({v : V | (G.neighborSet v).ncard = 1} : Set V) =
      ↑(Finset.univ.filter fun v : V => G.degree v = 1) := by
    ext v
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    have hnc : (G.neighborSet v).ncard = G.degree v := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset]
      congr 1
      exact (G.coe_neighborFinset v).symm
    rw [hnc]
  rw [hset, Set.ncard_coe_finset]

private lemma exists_key_descendant (hG : G.IsTree) (r w : V) (hwr : w ≠ r) :
    ∃ u : V, G.degree u = 1 ∧ w ∈ (treePath hG r u).support := by
  let S := Finset.univ.filter fun v : V => w ∈ (treePath hG r v).support
  have hwS : w ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ w, Walk.end_mem_support _⟩
  obtain ⟨u, huS, humax⟩ := Finset.exists_max_image S (fun v => G.dist r v) ⟨w, hwS⟩
  have hwu : w ∈ (treePath hG r u).support := (Finset.mem_filter.mp huS).2
  have hur : u ≠ r := by
    intro h
    subst h
    have hnil : treePath hG u u = Walk.nil := (path_eq_treePath hG Walk.IsPath.nil).symm
    rw [hnil] at hwu
    simp at hwu
    exact hwr hwu
  let pu := treePath hG r u
  have hpu : pu.IsPath := treePath_isPath hG r u
  have hlen : 0 < pu.length := by
    rw [← dist_eq_length_of_isPath hG hpu]
    exact Nat.pos_of_ne_zero fun h0 => hur ((hG.connected.dist_eq_zero_iff).mp h0).symm
  let prev := pu.getVert (pu.length - 1)
  have hprev_adj : G.Adj u prev := by
    have h := adj_getVert_succ (p := pu) (i := pu.length - 1) (by omega)
    have he : pu.length - 1 + 1 = pu.length := by omega
    rw [he, Walk.getVert_length] at h
    exact h.symm
  have hsub : G.neighborFinset u = {prev} := by
    ext z
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    constructor
    · intro hadj
      by_cases hz : z ∈ pu.support
      · exact hG.isAcyclic.eq_penultimate_of_adj_end hpu hadj hz
      · exfalso
        let pz := pu.concat hadj
        have hpz : pz.IsPath := hpu.concat hz hadj
        have heq : treePath hG r z = pz := (path_eq_treePath hG hpz).symm
        have hwz : w ∈ (treePath hG r z).support := by
          rw [heq, Walk.support_concat]
          exact List.mem_append_left [z] hwu
        have hzS : z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ z, hwz⟩
        have hle := humax z hzS
        rw [dist_eq_length_of_isPath hG hpu, dist_eq_length_of_isPath hG (treePath_isPath hG r z),
          heq, Walk.length_concat] at hle
        omega
    · intro rfl
      exact hprev_adj
  refine ⟨u, ?_, hwu⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hsub, Finset.card_singleton]

private lemma solve_H1 (hG : G.IsTree) (hcard : 1 < Fintype.card V) :
    ∃ (m : ℕ) (C : Fin m → Finset V),
      m + 3 ≤ 2 * {v : V | (G.neighborSet v).ncard = 1}.ncard ∧
      (∀ w : V, ∃ i, w ∈ C i) ∧
      ∀ i (x y : V), (∃ w ∈ C i, G.dist x w ≠ G.dist y w) →
        ((C i).filter fun w => G.dist x w = G.dist y w).card ≤ 1 ∧
        ∀ d : ℕ, ((C i).filter fun w => max (G.dist x w) (G.dist y w) = d).card ≤ 2 := by
  let L := Finset.univ.filter fun v : V => G.degree v = 1
  let B := Finset.univ.filter fun v : V => 3 ≤ G.degree v
  let K := Finset.univ.filter fun v : V => G.degree v ≠ 2
  have hBL : B.card + 2 ≤ L.card := branch_add_two_le_leaves hG hcard
  have hKeq : K = L ∪ B := by
    ext v
    have hpos := degree_pos_of_isTree hG hcard v
    simp only [K, L, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hdisjLB : Disjoint L B := Finset.disjoint_filter.mpr fun v _ h1 h3 => by omega
  have hKcard : K.card = L.card + B.card := by
    rw [hKeq, Finset.card_union_of_disjoint hdisjLB]
  have hLpos : 0 < L.card := by omega
  obtain ⟨r, hrL⟩ := Finset.card_pos.mp hLpos
  have hrK : r ∈ K := by
    rw [hKeq]
    exact Finset.mem_union_left B hrL
  let K' := K.erase r
  have hK'card : K'.card = K.card - 1 := Finset.card_erase_of_mem hrK
  have hm_bound : K'.card + 3 ≤ 2 * {v : V | (G.neighborSet v).ncard = 1}.ncard := by
    rw [← leaves_card_eq_ncard (G := G)]
    change K'.card + 3 ≤ 2 * L.card
    omega
  have hpar_ex : ∀ u : K', ∃ p ∈ (treePath hG r u.val).support.toFinset.filter
      (fun v => v ∈ K ∧ v ≠ u.val),
      ∀ v ∈ (treePath hG r u.val).support.toFinset.filter (fun v => v ∈ K ∧ v ≠ u.val),
        (treePath hG r u.val).support.idxOf v ≤ (treePath hG r u.val).support.idxOf p := by
    intro u
    let S := (treePath hG r u.val).support.toFinset.filter (fun v => v ∈ K ∧ v ≠ u.val)
    have hrS : r ∈ S := by
      refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (Walk.start_mem_support _), hrK, ?_⟩
      exact (Finset.mem_erase.mp u.property).1.symm
    exact Finset.exists_max_image S (fun v => (treePath hG r u.val).support.idxOf v) ⟨r, hrS⟩
  let par (u : K') : V := (hpar_ex u).choose
  have hpar_mem (u : K') : par u ∈ (treePath hG r u.val).support :=
    List.mem_toFinset.mp (Finset.mem_filter.mp (hpar_ex u).choose_spec.1).1
  have hpar_K (u : K') : par u ∈ K :=
    (Finset.mem_filter.mp (hpar_ex u).choose_spec.1).2.1
  have hpar_ne (u : K') : par u ≠ u.val :=
    (Finset.mem_filter.mp (hpar_ex u).choose_spec.1).2.2
  have hpar_max (u : K') : ∀ v ∈ (treePath hG r u.val).support, v ∈ K → v ≠ u.val →
      (treePath hG r u.val).support.idxOf v ≤ (treePath hG r u.val).support.idxOf (par u) := by
    intro v hvp hvK hvu
    exact (hpar_ex u).choose_spec.2 v
      (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hvp, hvK, hvu⟩)
  let seg (u : K') : G.Walk (par u) u.val :=
    (treePath hG r u.val).dropUntil (par u) (hpar_mem u)
  have hseg_path (u : K') : (seg u).IsPath :=
    (treePath_isPath hG r u.val).dropUntil (hpar_mem u)
  have hseg_deg2 (u : K') : ∀ i : ℕ, 0 < i → i < (seg u).length →
      G.degree ((seg u).getVert i) = 2 := by
    intro i hi0 hilt
    let w := (seg u).getVert i
    have hw_seg : w ∈ (seg u).support := Walk.getVert_mem_support (seg u) i
    have hw_pu : w ∈ (treePath hG r u.val).support :=
      Walk.support_dropUntil_subset_support _ (hpar_mem u) hw_seg
    have hw_ne_par : w ≠ par u := by
      intro heq
      have h0 : (seg u).getVert 0 = par u := Walk.getVert_zero _
      have := getVert_injOn (hseg_path u) hilt.le (Nat.zero_le _) (heq.trans h0.symm)
      omega
    have hw_ne_u : w ≠ u.val := by
      intro heq
      have hl : (seg u).getVert (seg u).length = u.val := Walk.getVert_length _
      have := getVert_injOn (hseg_path u) hilt.le le_rfl (heq.trans hl.symm)
      omega
    by_contra hd2
    have hwK : w ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hd2⟩
    have hle1 := hpar_max u w hw_pu hwK hw_ne_u
    have hle2 := (mem_support_dropUntil_iff (treePath_isPath hG r u.val)
      (hpar_mem u) hw_pu).mp hw_seg
    have hidx : (treePath hG r u.val).support.idxOf w =
        (treePath hG r u.val).support.idxOf (par u) := by omega
    have h1 := Walk.getVert_support_idxOf (treePath hG r u.val) hw_pu
    have h2 := Walk.getVert_support_idxOf (treePath hG r u.val) (hpar_mem u)
    rw [hidx] at h1
    exact hw_ne_par (h1.symm.trans h2)
  let e : Fin K'.card ≃ K' := (Fintype.equivOfCardEq (by simp)).symm
  let C : Fin K'.card → Finset V := fun i => (seg (e i)).support.toFinset
  have hC_symm : ∀ u : K', C (e.symm u) = (seg u).support.toFinset := by
    intro u
    change (seg (e (e.symm u))).support.toFinset = (seg u).support.toFinset
    rw [Equiv.apply_symm_apply]
  refine ⟨K'.card, C, hm_bound, ?_, ?_⟩
  · intro w
    by_cases hwr : w = r
    · have hK'ne : K'.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h0
        have : K'.card = 0 := by rw [h0]; simp
        omega
      obtain ⟨u0, hu0, hmin⟩ := Finset.exists_min_image K' (fun u => G.dist r u) hK'ne
      let uk : K' := ⟨u0, hu0⟩
      have hpar_eq_r : par uk = r := by
        by_contra hnr
        have hparK' : par uk ∈ K' := Finset.mem_erase.mpr ⟨hnr, hpar_K uk⟩
        have hle := hmin (par uk) hparK'
        have hadd := dist_eq_add_of_mem_support hG (treePath_isPath hG r u0) (hpar_mem uk)
        have hpos : 0 < G.dist (par uk) u0 :=
          Nat.pos_of_ne_zero fun h0 => hpar_ne uk ((hG.connected.dist_eq_zero_iff).mp h0)
        omega
      refine ⟨e.symm uk, ?_⟩
      rw [hC_symm uk, List.mem_toFinset, hwr, ← hpar_eq_r]
      exact Walk.start_mem_support (seg uk)
    · by_cases hwK : w ∈ K
      · let wk : K' := ⟨w, Finset.mem_erase.mpr ⟨hwr, hwK⟩⟩
        refine ⟨e.symm wk, ?_⟩
        rw [hC_symm wk, List.mem_toFinset]
        exact Walk.end_mem_support (seg wk)
      · obtain ⟨u1, hu1deg, hwu1⟩ := exists_key_descendant hG r w hwr
        let T := K'.filter fun u => w ∈ (treePath hG r u).support
        have hu1K' : u1 ∈ K' := by
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ u1, by omega⟩⟩
          intro h
          subst h
          have hnil : treePath hG u1 u1 = Walk.nil := (path_eq_treePath hG Walk.IsPath.nil).symm
          rw [hnil] at hwu1
          simp at hwu1
          exact hwr hwu1
        have hTne : T.Nonempty := ⟨u1, Finset.mem_filter.mpr ⟨hu1K', hwu1⟩⟩
        obtain ⟨u0, hu0T, hmin⟩ := Finset.exists_min_image T (fun u => G.dist r u) hTne
        have hu0K' : u0 ∈ K' := (Finset.mem_filter.mp hu0T).1
        have hwu0 : w ∈ (treePath hG r u0).support := (Finset.mem_filter.mp hu0T).2
        let uk : K' := ⟨u0, hu0K'⟩
        refine ⟨e.symm uk, ?_⟩
        rw [hC_symm uk, List.mem_toFinset]
        change w ∈ ((treePath hG r u0).dropUntil (par uk) (hpar_mem uk)).support
        rw [mem_support_dropUntil_iff (treePath_isPath hG r u0) (hpar_mem uk) hwu0]
        by_contra hlt
        push Not at hlt
        have hpar_ne_r : par uk ≠ r := by
          intro hpr
          have h0 : (treePath hG r u0).support.idxOf r = 0 := by
            cases hsup : (treePath hG r u0).support with
            | nil => exact absurd hsup (Walk.support_ne_nil _)
            | cons a as =>
              have ha : a = r := by
                have := Walk.cons_tail_support (treePath hG r u0)
                rw [hsup] at this
                exact (List.cons.inj this).1.symm
              subst ha
              simp
          rw [hpr, h0] at hlt
          omega
        have hparK' : par uk ∈ K' := Finset.mem_erase.mpr ⟨hpar_ne_r, hpar_K uk⟩
        have hwtake : w ∈ ((treePath hG r u0).takeUntil (par uk) (hpar_mem uk)).support :=
          (mem_support_takeUntil_iff (treePath_isPath hG r u0) (hpar_mem uk) hwu0).mpr hlt.le
        have heq_take : treePath hG r (par uk) =
            (treePath hG r u0).takeUntil (par uk) (hpar_mem uk) :=
          (path_eq_treePath hG ((treePath_isPath hG r u0).takeUntil (hpar_mem uk))).symm
        have hw_par : w ∈ (treePath hG r (par uk)).support := heq_take ▸ hwtake
        have hparT : par uk ∈ T := Finset.mem_filter.mpr ⟨hparK', hw_par⟩
        have hle := hmin (par uk) hparT
        have hadd := dist_eq_add_of_mem_support hG (treePath_isPath hG r u0) (hpar_mem uk)
        have hpos : 0 < G.dist (par uk) u0 :=
          Nat.pos_of_ne_zero fun h0 => hpar_ne uk ((hG.connected.dist_eq_zero_iff).mp h0)
        omega
  · intro i x y hne
    exact deg2_path_distance_props hG (hseg_path (e i)) (hseg_deg2 (e i)) x y hne

end TreeFinite

end OMA.TreePathCoverProof

theorem OMA.solution : OMA.R_arxiv_1908_05879_R1_H2_R2.H1 := by
  intro V _ G hG hcard
  exact OMA.TreePathCoverProof.solve_H1 hG hcard
