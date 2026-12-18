import OMAStatements.S_opg_hamiltonian_cycles_in_line_graphs

namespace OMA.R_opg_hamiltonian_cycles_in_line_graphs_R2

open OMA.S_opg_hamiltonian_cycles_in_line_graphs

/-- Sparse 4-connected claw-free line graphs of order `≥ 9` with minimum degree exactly `4`:
every such graph is Hamiltonian. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    IsLineGraph G → IsKConnected G 4 →
    9 ≤ Fintype.card V →
    (∀ v a b c : V, G.Adj v a → G.Adj v b → G.Adj v c →
      a ≠ b → a ≠ c → b ≠ c → G.Adj a b ∨ G.Adj a c ∨ G.Adj b c) →
    (∀ v : V, 4 ≤ (G.neighborSet v).ncard) →
    (∃ v : V, (G.neighborSet v).ncard = 4) →
    (∃ v : V, 2 * (G.neighborSet v).ncard < Fintype.card V) →
    G.IsHamiltonian

/-- Sparse 4-connected claw-free line graphs of order `≥ 11` with minimum degree at least `5`:
every such graph is Hamiltonian. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    IsLineGraph G → IsKConnected G 4 →
    11 ≤ Fintype.card V →
    (∀ v a b c : V, G.Adj v a → G.Adj v b → G.Adj v c →
      a ≠ b → a ≠ c → b ≠ c → G.Adj a b ∨ G.Adj a c ∨ G.Adj b c) →
    (∀ v : V, 5 ≤ (G.neighborSet v).ncard) →
    (∃ v : V, 2 * (G.neighborSet v).ncard < Fintype.card V) →
    G.IsHamiltonian

section

/-- Every line graph is claw-free (no induced `K_{1,3}`). -/
private lemma isLineGraph_clawFree {V : Type} {G : SimpleGraph V} (hL : IsLineGraph G) :
    ∀ v a b c : V, G.Adj v a → G.Adj v b → G.Adj v c →
      a ≠ b → a ≠ c → b ≠ c → G.Adj a b ∨ G.Adj a c ∨ G.Adj b c := by
  rcases hL with ⟨W, H, ⟨e⟩⟩
  intro v a b c hva hvb hvc hab hac hbc
  have hva' : H.lineGraph.Adj (e v) (e a) := (e.map_rel_iff).mpr hva
  have hvb' : H.lineGraph.Adj (e v) (e b) := (e.map_rel_iff).mpr hvb
  have hvc' : H.lineGraph.Adj (e v) (e c) := (e.map_rel_iff).mpr hvc
  rcases hva'.2 with ⟨wa, hwa_v, hwa_a⟩
  rcases hvb'.2 with ⟨wb, hwb_v, hwb_b⟩
  rcases hvc'.2 with ⟨wc, hwc_v, hwc_c⟩
  have hpair : ∃ x y : W, (e v).1 = s(x, y) := by
    induction (e v).1 using Sym2.ind with
    | _ x y => exact ⟨x, y, rfl⟩
  rcases hpair with ⟨x, y, hxy⟩
  have hmem_pair : ∀ w : W, w ∈ (e v).1 → w = x ∨ w = y := by
    intro w hw
    rw [hxy] at hw
    exact Sym2.mem_iff.mp hw
  have ha_xy : wa = x ∨ wa = y := hmem_pair wa hwa_v
  have hb_xy : wb = x ∨ wb = y := hmem_pair wb hwb_v
  have hc_xy : wc = x ∨ wc = y := hmem_pair wc hwc_v
  have hmk : ∀ u₁ u₂ : V, u₁ ≠ u₂ → ∀ w : W, w ∈ ((e u₁).1 : Set W) → w ∈ ((e u₂).1 : Set W) →
      G.Adj u₁ u₂ := by
    intro u₁ u₂ hne w hw₁ hw₂
    apply (e.map_rel_iff).mp
    exact ⟨fun h => hne (e.injective h), ⟨w, hw₁, hw₂⟩⟩
  rcases ha_xy with hax | hay <;> rcases hb_xy with hbx | hby
  · left; exact hmk a b hab x (hax ▸ hwa_a) (hbx ▸ hwb_b)
  · rcases hc_xy with hcx | hcy
    · right; left; exact hmk a c hac x (hax ▸ hwa_a) (hcx ▸ hwc_c)
    · right; right; exact hmk b c hbc y (hby ▸ hwb_b) (hcy ▸ hwc_c)
  · rcases hc_xy with hcx | hcy
    · right; right; exact hmk b c hbc x (hbx ▸ hwb_b) (hcx ▸ hwc_c)
    · right; left; exact hmk a c hac y (hay ▸ hwa_a) (hcy ▸ hwc_c)
  · left; exact hmk a b hab y (hay ▸ hwa_a) (hby ▸ hwb_b)

/-- A `k`-connected graph (`k ≥ 1`) is connected. -/
private lemma connected_of_isKConnected {V : Type} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k) (hconn : IsKConnected G k) : G.Connected := by
  have hind := hconn.2 ∅ (by simp; omega)
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by have := hconn.1; omega)
  refine ⟨fun u v => ?_⟩
  have hu : u ∈ ((∅ : Finset V) : Set V)ᶜ := by simp
  have hv : v ∈ ((∅ : Finset V) : Set V)ᶜ := by simp
  rcases hind ⟨u, hu⟩ ⟨v, hv⟩ with ⟨w⟩
  exact ⟨w.map (SimpleGraph.Embedding.induce _).toHom⟩

/-- Every vertex in a `k`-connected graph has degree at least `k`. -/
private lemma min_degree_of_isKConnected {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hconn : IsKConnected G k) :
    ∀ v : V, k ≤ G.degree v := by
  intro v
  by_contra hlt
  push Not at hlt
  let S : Finset V := G.neighborFinset v
  have hScard : S.card < k := by
    simpa [S, SimpleGraph.card_neighborFinset_eq_degree] using hlt
  have hv_not_S : v ∉ S := by
    simp [S, SimpleGraph.mem_neighborFinset]
  have hcard_ins : (insert v S).card < Fintype.card V := by
    rw [Finset.card_insert_of_notMem hv_not_S]
    have := hconn.1
    omega
  have hne_univ : insert v S ≠ Finset.univ := by
    intro h
    rw [h, Finset.card_univ] at hcard_ins
    omega
  have hex_u : ∃ u : V, u ∉ insert v S := by
    by_contra hall
    push Not at hall
    apply hne_univ
    ext u
    simp [hall u]
  rcases hex_u with ⟨u, hu_not⟩
  have hu_ne : u ≠ v := fun h => hu_not (h ▸ Finset.mem_insert_self v S)
  have hu_not_S : u ∉ S := fun h => hu_not (Finset.mem_insert_of_mem h)
  have hind := hconn.2 S hScard
  have hv_c : v ∈ (S : Set V)ᶜ := by simpa using hv_not_S
  have hu_c : u ∈ (S : Set V)ᶜ := by simpa using hu_not_S
  rcases hind ⟨v, hv_c⟩ ⟨u, hu_c⟩ with ⟨w⟩
  cases w with
  | nil => exact hu_ne rfl
  | @cons _ x _ hadj _ =>
    have hx_not_S : x.1 ∉ S := fun h => x.2 (Finset.mem_coe.mpr h)
    have hvx : G.Adj v x.1 := hadj
    exact hx_not_S ((SimpleGraph.mem_neighborFinset G v x.1).mpr hvx)

/-- Connectedness cut lemma: if `G` is connected and `L` is a nonempty `Nodup` list with
`L.length < |V|`, there exists an edge between some `x ∈ L` and some `w ∉ L`. -/
private lemma exists_edge_out_of_list {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) {L : List V}
    (hne : L ≠ []) (hnd : L.Nodup) (hlt : L.length < Fintype.card V) :
    ∃ x ∈ L, ∃ w, w ∉ L ∧ G.Adj x w := by
  have hcard : L.toFinset.card < Fintype.card V := by
    rw [List.toFinset_card_of_nodup hnd]; exact hlt
  have hne_univ : L.toFinset ≠ Finset.univ := by
    intro h; rw [h, Finset.card_univ] at hcard; omega
  have hex_out : ∃ y : V, y ∉ L := by
    by_contra hall
    push Not at hall
    apply hne_univ
    ext y
    simp [hall y]
  rcases hex_out with ⟨y, hy_not⟩
  rcases List.exists_mem_of_ne_nil L hne with ⟨x0, hx0⟩
  rcases hconn x0 y with ⟨w⟩
  have hwalk : ∀ {a b : V} (p : G.Walk a b), a ∈ L → b ∉ L →
      ∃ x ∈ L, ∃ z, z ∉ L ∧ G.Adj x z := by
    intro a b p
    induction p with
    | nil => intro ha hna; exact absurd ha hna
    | cons hadj p' ih =>
      rename_i a' c b'
      intro ha' hnb'
      by_cases hc : c ∈ L
      · exact ih hc hnb'
      · exact ⟨a', ha', c, hc, hadj⟩
  exact hwalk w hx0 hy_not

/-- Rotation-extension lemma: if `C` is a `Nodup` cyclic chain of length `k` (`2 ≤ k < |V|`)
in a connected graph `G`, there exists a `Nodup` chain of length `k + 1`. -/
private lemma exists_longer_chain_of_cycle {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) {C : List V}
    (hnd : C.Nodup) (hch : C.IsChain G.Adj) (hge2 : 2 ≤ C.length)
    (hlt : C.length < Fintype.card V)
    (hclose : G.Adj (C[C.length - 1]'(by omega)) (C[0]'(by omega))) :
    ∃ L' : List V, L'.length = C.length + 1 ∧ L'.Nodup ∧ L'.IsChain G.Adj := by
  have hne : C ≠ [] := by intro h; subst h; simp at hge2
  rcases exists_edge_out_of_list hconn hne hnd hlt with ⟨x, hxC, w, hw_not, hxw⟩
  set k := C.length with hk_def
  set r := C.idxOf x with hr_def
  have hr_lt : r < k := List.idxOf_lt_length_of_mem hxC
  have hr_get : C[r]'hr_lt = x := List.getElem_idxOf hr_lt
  let rot : Fin k → V := fun i => C[(r + i.1) % k]'(Nat.mod_lt _ (by omega))
  have hrot_inj : Function.Injective rot := by
    intro i j hij
    have hnd_get := List.nodup_iff_injective_getElem.mp hnd
    have hidx : (⟨(r + i.1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
        ⟨(r + j.1) % k, Nat.mod_lt _ (by omega)⟩ := hnd_get hij
    have hmod : (r + i.1) % k = (r + j.1) % k := congrArg Fin.val hidx
    have hi := i.2; have hj := j.2
    apply Fin.ext
    by_cases hri : r + i.1 < k <;> by_cases hrj : r + j.1 < k
    · rw [Nat.mod_eq_of_lt hri, Nat.mod_eq_of_lt hrj] at hmod; omega
    · rw [Nat.mod_eq_of_lt hri, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
    · rw [Nat.mod_eq_of_lt hrj, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
  let R : List V := List.ofFn rot
  have hR_len : R.length = k := List.length_ofFn
  have hR_nd : R.Nodup := List.nodup_ofFn.mpr hrot_inj
  have hR_ch : R.IsChain G.Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [R, List.getElem_ofFn, rot]
    have hstep_mod : ∀ (a : ℕ) (ha : a < k),
        G.Adj (C[a]'(by omega))
          (C[(a + 1) % k]'(by have := Nat.mod_lt (a + 1) (by omega : 0 < k); omega)) := by
      intro a ha
      by_cases hlast : a + 1 = k
      · have hmod0 : (a + 1) % k = 0 := by rw [hlast, Nat.mod_self]
        have ha_eq : a = C.length - 1 := by omega
        have h1 : C[a]'(by omega) = C[C.length - 1]'(by omega) := by congr 1
        have h2 : C[(a + 1) % k]'(by have := Nat.mod_lt (a + 1) (by omega : 0 < k); omega) =
            C[0]'(by omega) := by congr 1
        rw [h1, h2]
        exact hclose
      · have hmod1 : (a + 1) % k = a + 1 := Nat.mod_eq_of_lt (by omega)
        have hch_get := List.isChain_iff_getElem.mp hch
        have h2 : C[(a + 1) % k]'(by have := Nat.mod_lt (a + 1) (by omega : 0 < k); omega) =
            C[a + 1]'(by omega) := by congr 1
        rw [h2]
        exact hch_get a (by omega)
    have hmod_next : (r + (i + 1)) % k = ((r + i) % k + 1) % k := by
      rw [← Nat.add_assoc, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < k)]
    have hres := hstep_mod ((r + i) % k) (Nat.mod_lt _ (by omega))
    have h2 : C[(r + (i + 1)) % k]'(Nat.mod_lt _ (by omega)) =
        C[((r + i) % k + 1) % k]'(Nat.mod_lt _ (by omega)) := by congr 1
    rw [h2]
    exact hres
  have hw_not_R : w ∉ R := by
    intro hwR
    rcases List.mem_ofFn.mp hwR with ⟨j, hj⟩
    apply hw_not
    rw [← hj]
    exact List.getElem_mem _
  have hR_head_adj : G.Adj w (R[0]'(by rw [hR_len]; omega)) := by
    simp only [R, List.getElem_ofFn, rot, add_zero, Nat.mod_eq_of_lt hr_lt, hr_get]
    exact G.symm.symm _ _ hxw
  refine ⟨w :: R, by simp [hR_len], List.nodup_cons.mpr ⟨hw_not_R, hR_nd⟩, ?_⟩
  match hR_eq : R with
  | [] => rw [hR_eq] at hR_len; simp at hR_len; omega
  | a :: tl =>
    have ha0 : a = R[0]'(by rw [hR_len]; omega) := by simp [hR_eq]
    have hch_tl : (a :: tl).IsChain G.Adj := hR_eq ▸ hR_ch
    exact List.IsChain.cons_cons (ha0 ▸ hR_head_adj) hch_tl

/-- Convert a full `Nodup` cyclic chain `C` of length `|V| ≥ 3` into `G.IsHamiltonian`. -/
private lemma isHamiltonian_of_full_cycle {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {C : List V} (h3 : 3 ≤ Fintype.card V)
    (hClen : C.length = Fintype.card V) (hCnd : C.Nodup) (hCch : C.IsChain G.Adj)
    (hCclose : G.Adj (C[C.length - 1]'(by omega)) (C[0]'(by omega))) :
    G.IsHamiltonian := by
  let m : ℕ := Fintype.card V - 2
  have hm : m + 2 = Fintype.card V := by omega
  let f : Fin (m + 2) → V := fun i => C[i.1]'(by omega)
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hnd_get := List.nodup_iff_injective_getElem.mp hCnd
    have heq := congrArg Fin.val
      (hnd_get (a₁ := ⟨i.1, by omega⟩) (a₂ := ⟨j.1, by omega⟩) hij)
    exact Fin.ext (by dsimp only at heq; exact heq)
  have hf_adj : ∀ a : Fin (m + 2),
      G.Adj (f a) (f ⟨(a.1 + 1) % (m + 2), Nat.mod_lt _ (by omega)⟩) := by
    intro a
    dsimp only [f]
    by_cases hlast : a.1 + 1 = m + 2
    · have hmod0 : (a.1 + 1) % (m + 2) = 0 := by rw [hlast, Nat.mod_self]
      have h1 : C[a.1]'(by omega) = C[C.length - 1]'(by omega) := by congr 1; omega
      have h2 : C[(a.1 + 1) % (m + 2)]'(by have := Nat.mod_lt (a.1 + 1) (by omega : 0 < m + 2); omega) =
          C[0]'(by omega) := by congr 1
      rw [h1, h2]
      exact hCclose
    · have hmod1 : (a.1 + 1) % (m + 2) = a.1 + 1 := Nat.mod_eq_of_lt (by omega)
      have hch_get := List.isChain_iff_getElem.mp hCch
      have h2 : C[(a.1 + 1) % (m + 2)]'(by have := Nat.mod_lt (a.1 + 1) (by omega : 0 < m + 2); omega) =
          C[a.1 + 1]'(by omega) := by congr 1
      rw [h2]
      exact hch_get a.1 (by omega)
  have hstep : ∀ a b : Fin (m + 2), b - a = 1 → G.Adj (f a) (f b) := by
    intro a b hab
    have hba : b = a + 1 := sub_eq_iff_eq_add'.mp hab
    have hb_eq : b = ⟨(a.1 + 1) % (m + 2), Nat.mod_lt _ (by omega)⟩ := by
      rw [hba]
      apply Fin.ext
      simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < m + 2)]
    rw [hb_eq]
    exact hf_adj a
  have hcopy : SimpleGraph.IsContained (SimpleGraph.cycleGraph (m + 2)) G :=
    ⟨⟨⟨f, fun {a b} hab => (SimpleGraph.cycleGraph_adj.mp hab).elim
      (fun h => G.symm.symm _ _ (hstep b a h)) (hstep a b)⟩, hf_inj⟩⟩
  obtain ⟨v, c, hc, hlen⟩ := (SimpleGraph.cycleGraph_isContained_iff (by omega)).mp hcopy
  exact fun _ => ⟨v, c,
    SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨hc, hlen.trans hm⟩⟩

/-- Dirac's theorem (1952): every finite connected graph on `|V| ≥ 3` vertices with
`∀ v, |V| ≤ 2 * deg(v)` is Hamiltonian. -/
private lemma dirac_isHamiltonian {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3 : 3 ≤ Fintype.card V) (hconn : G.Connected)
    (hdirac : ∀ v : V, Fintype.card V ≤ 2 * G.degree v) :
    G.IsHamiltonian := by
  classical
  let P : ℕ → Prop := fun len =>
    ∃ L : List V, L.length = len ∧ L.Nodup ∧ L.IsChain G.Adj
  have hP1 : P 1 := by
    have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    rcases hne with ⟨v0⟩
    exact ⟨[v0], rfl, by simp, by simp⟩
  have hP_bdd : ∀ len, P len → len ≤ Fintype.card V := by
    rintro len ⟨L, rfl, hnd, _⟩
    simpa using hnd.length_le_card
  let S : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter P
  have hS_ne : S.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hP1⟩⟩
  let k := S.max' hS_ne
  have hk_mem : k ∈ S := Finset.max'_mem S hS_ne
  have hPk : P k := (Finset.mem_filter.mp hk_mem).2
  have hk_le : k ≤ Fintype.card V := hP_bdd k hPk
  have hk_max : ∀ len, P len → len ≤ k := fun len hPlen =>
    Finset.le_max' S len (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hP_bdd len hPlen)), hPlen⟩)
  rcases hPk with ⟨L, hLlen, hLnd, hLch⟩
  have hk_ge2 : 2 ≤ k := by
    have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    rcases hne with ⟨v0⟩
    rcases Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card V) v0 with ⟨v1, hv1⟩
    rcases hconn v0 v1 with ⟨w⟩
    cases w with
    | nil => exact absurd rfl hv1.symm
    | @cons _ u _ hadj _ =>
      exact hk_max 2 ⟨[v0, u], rfl, by simp [G.ne_of_adj hadj], by simp [hadj]⟩
  let v0 : V := L[0]'(by omega)
  let vk : V := L[k - 1]'(by omega)
  have hv0_nb_in : ∀ w : V, G.Adj v0 w → w ∈ L := by
    intro w hadj
    by_contra hw_not
    have hnd' : (w :: L).Nodup := List.nodup_cons.mpr ⟨hw_not, hLnd⟩
    have hch' : (w :: L).IsChain G.Adj := by
      match hLeq : L with
      | [] => simp at hLlen; omega
      | a :: tl =>
        have ha : a = v0 := by simp [v0, hLeq]
        exact List.IsChain.cons_cons (ha ▸ G.symm.symm _ _ hadj) hLch
    have := hk_max (k + 1) ⟨w :: L, by simp [hLlen], hnd', hch'⟩
    omega
  have hvk_nb_in : ∀ w : V, G.Adj vk w → w ∈ L := by
    intro w hadj
    by_contra hw_not
    have hnd' : (w :: L.reverse).Nodup :=
      List.nodup_cons.mpr ⟨fun h => hw_not (List.mem_reverse.mp h), List.nodup_reverse.mpr hLnd⟩
    have hch_rev : L.reverse.IsChain G.Adj := by
      rw [List.isChain_reverse]
      exact hLch.imp (fun {a b} h => G.symm.symm _ _ h)
    have hch' : (w :: L.reverse).IsChain G.Adj := by
      match hLeq : L.reverse with
      | [] =>
        have : L.length = 0 := by simpa [hLeq] using (List.length_reverse (as := L)).symm
        omega
      | a :: tl =>
        have ha : a = vk := by
          have hget0 : L.reverse[0]'(by rw [List.length_reverse]; omega) = a := by simp [hLeq]
          have hrev0 : L.reverse[0]'(by rw [List.length_reverse]; omega) = L[L.length - 1]'(by omega) := by
            rw [List.getElem_reverse]; congr 1
          rw [← hget0, hrev0]
          simp [vk, hLlen]
        have hch_tl : (a :: tl).IsChain G.Adj := hLeq ▸ hch_rev
        exact List.IsChain.cons_cons (ha ▸ G.symm.symm _ _ hadj) hch_tl
    have := hk_max (k + 1) ⟨w :: L.reverse, by simp [hLlen], hnd', hch'⟩
    omega
  -- Pigeonhole on `Fin (k - 1)` produces a `k`-cycle `C` (valid for ALL `k ≤ |V|`, including `k = |V|`).
  let A : Finset (Fin (k - 1)) :=
    Finset.univ.filter (fun i => G.Adj v0 (L[i.1 + 1]'(by omega)))
  let B : Finset (Fin (k - 1)) :=
    Finset.univ.filter (fun i => G.Adj vk (L[i.1]'(by omega)))
  have hA_card : A.card = G.degree v0 := by
    have himg : G.neighborFinset v0 = A.image (fun i => L[i.1 + 1]'(by omega)) := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image, A, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · intro hadj
        have hwL := hv0_nb_in w hadj
        set idx := L.idxOf w
        have hidx_lt : idx < L.length := List.idxOf_lt_length_of_mem hwL
        have hidx_get : L[idx]'hidx_lt = w := List.getElem_idxOf hidx_lt
        have hidx_ne0 : idx ≠ 0 := by
          intro h0
          have : v0 = w := by simpa [v0, h0] using hidx_get
          exact G.loopless.irrefl v0 (this ▸ hadj)
        refine ⟨⟨idx - 1, by omega⟩, ?_, ?_⟩
        · simpa [Nat.sub_add_cancel (by omega : 1 ≤ idx), hidx_get] using hadj
        · simpa [Nat.sub_add_cancel (by omega : 1 ≤ idx)] using hidx_get
      · rintro ⟨i, hadj, rfl⟩; exact hadj
    rw [← SimpleGraph.card_neighborFinset_eq_degree, himg, Finset.card_image_of_injective]
    intro i j hij
    have hnd_get := List.nodup_iff_injective_getElem.mp hLnd
    have heq := congrArg Fin.val (hnd_get (a₁ := ⟨i.1 + 1, by omega⟩) (a₂ := ⟨j.1 + 1, by omega⟩) hij)
    exact Fin.ext (by dsimp only at heq; omega)
  have hB_card : B.card = G.degree vk := by
    have himg : G.neighborFinset vk = B.image (fun i => L[i.1]'(by omega)) := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image, B, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · intro hadj
        have hwL := hvk_nb_in w hadj
        set idx := L.idxOf w
        have hidx_lt : idx < L.length := List.idxOf_lt_length_of_mem hwL
        have hidx_get : L[idx]'hidx_lt = w := List.getElem_idxOf hidx_lt
        have hidx_ne : idx ≠ k - 1 := by
          intro hlast
          have : vk = w := by simpa [vk, hlast] using hidx_get
          exact G.loopless.irrefl vk (this ▸ hadj)
        refine ⟨⟨idx, by omega⟩, ?_, hidx_get⟩
        simpa [hidx_get] using hadj
      · rintro ⟨i, hadj, rfl⟩; exact hadj
    rw [← SimpleGraph.card_neighborFinset_eq_degree, himg, Finset.card_image_of_injective]
    intro i j hij
    have hnd_get := List.nodup_iff_injective_getElem.mp hLnd
    have heq := congrArg Fin.val (hnd_get (a₁ := ⟨i.1, by omega⟩) (a₂ := ⟨j.1, by omega⟩) hij)
    exact Fin.ext (by dsimp only at heq; omega)
  have hinter_ne : (A ∩ B).Nonempty := by
    have h1 := Finset.card_union_add_card_inter A B
    have h2 : (A ∪ B).card ≤ k - 1 := by simpa using Finset.card_le_univ (A ∪ B)
    have hd0 := hdirac v0
    have hdk := hdirac vk
    exact Finset.card_pos.mp (by omega)
  rcases hinter_ne with ⟨i, hiAB⟩
  have hiA : G.Adj v0 (L[i.1 + 1]'(by omega)) := (Finset.mem_filter.mp (Finset.mem_inter.mp hiAB).1).2
  have hiB : G.Adj vk (L[i.1]'(by omega)) := (Finset.mem_filter.mp (Finset.mem_inter.mp hiAB).2).2
  let L1 := L.take (i.1 + 1)
  let L2 := (L.drop (i.1 + 1)).reverse
  let C := L1 ++ L2
  have hL1_len : L1.length = i.1 + 1 := by simp [L1]; omega
  have hL2_len : L2.length = k - (i.1 + 1) := by simp [L2, hLlen]
  have hC_len : C.length = k := by simp [C, hL1_len, hL2_len]; omega
  have hC_perm : C.Perm L := by
    have h1 : L.take (i.1 + 1) ++ L.drop (i.1 + 1) = L := List.take_append_drop (i.1 + 1) L
    have h2 : L2.Perm (L.drop (i.1 + 1)) := List.reverse_perm _
    simpa [C, L1, h1] using List.Perm.append_left L1 h2
  have hC_nd : C.Nodup := hC_perm.nodup_iff.mpr hLnd
  have hL1_ch : L1.IsChain G.Adj := by
    rw [List.isChain_iff_getElem]
    intro j hj
    have hch_get := List.isChain_iff_getElem.mp hLch
    simpa [L1] using hch_get j (by omega)
  have hL2_ch : L2.IsChain G.Adj := by
    rw [List.isChain_reverse]
    have hdrop_ch : (L.drop (i.1 + 1)).IsChain G.Adj := by
      rw [List.isChain_iff_getElem]
      intro j hj
      have hch_get := List.isChain_iff_getElem.mp hLch
      simpa [Nat.add_assoc] using hch_get (i.1 + 1 + j) (by simp at hj; omega)
    exact hdrop_ch.imp (fun {a b} h => G.symm.symm _ _ h)
  have hC_ch : C.IsChain G.Adj := by
    rw [List.isChain_iff_getElem]
    intro j hj
    by_cases hj1 : j + 1 < L1.length
    · have hget1 : C[j]'(by omega) = L1[j]'(by omega) := List.getElem_append_left (by omega)
      have hget2 : C[j + 1]'(by omega) = L1[j + 1]'hj1 := List.getElem_append_left hj1
      rw [hget1, hget2]
      exact List.isChain_iff_getElem.mp hL1_ch j hj1
    · by_cases hjeq : j + 1 = L1.length
      · have hget1 : C[j]'(by omega) = L[i.1]'(by omega) := by
          rw [List.getElem_append_left (by omega)]
          simp [L1, show j = i.1 by omega]
        have hget2 : C[j + 1]'(by omega) = vk := by
          rw [List.getElem_append_right (by omega)]
          have h0 : j + 1 - L1.length = 0 := by omega
          simp only [L2, h0, List.getElem_reverse, List.length_drop, hLlen, List.getElem_drop, vk]
          congr 1; omega
        rw [hget1, hget2]
        exact G.symm.symm _ _ hiB
      · have hget1 : C[j]'(by omega) = L2[j - L1.length]'(by omega) :=
          List.getElem_append_right (by omega)
        have hget2 : C[j + 1]'(by omega) = L2[j - L1.length + 1]'(by omega) := by
          rw [List.getElem_append_right (by omega)]
          congr 1; omega
        rw [hget1, hget2]
        exact List.isChain_iff_getElem.mp hL2_ch (j - L1.length) (by omega)
  have hC_close : G.Adj (C[C.length - 1]'(by omega)) (C[0]'(by omega)) := by
    have hlast : C[C.length - 1]'(by omega) = L[i.1 + 1]'(by omega) := by
      rw [List.getElem_append_right (by omega)]
      simp only [L2, List.getElem_reverse, List.length_drop, hLlen, List.getElem_drop]
      congr 1; omega
    have hfirst : C[0]'(by omega) = v0 := by
      rw [List.getElem_append_left (by omega)]
      simp [L1, v0]
    rw [hlast, hfirst]
    exact G.symm.symm _ _ hiA
  by_cases hfull : k = Fintype.card V
  · exact isHamiltonian_of_full_cycle h3 (hC_len.trans hfull) hC_nd hC_ch hC_close
  · exfalso
    rcases exists_longer_chain_of_cycle hconn hC_nd hC_ch (by omega) (by omega) hC_close with
      ⟨L', hL'len, hL'nd, hL'ch⟩
    have := hk_max (k + 1) ⟨L', by omega, hL'nd, hL'ch⟩
    omega

/-- `ncard (G.neighborSet v)` equals `G.degree v`. -/
private lemma ncard_neighborSet_eq_degree {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.neighborSet v).ncard = G.degree v := by
  simpa [SimpleGraph.coe_neighborFinset, SimpleGraph.card_neighborFinset_eq_degree] using
    (Set.ncard_coe_finset (G.neighborFinset v))

end

theorem main : H1 → H2 → type_of% @OMA.S_opg_hamiltonian_cycles_in_line_graphs.main := by
  classical
  intro h1 h2 V _ _ G hL h4
  have hclaw := isLineGraph_clawFree hL
  have hconn := connected_of_isKConnected (by omega) h4
  have hdeg4 : ∀ v : V, 4 ≤ G.degree v := min_degree_of_isKConnected h4
  have hncard4 : ∀ v : V, 4 ≤ (G.neighborSet v).ncard := fun v => by
    rw [ncard_neighborSet_eq_degree]; exact hdeg4 v
  by_cases hdirac : ∀ v : V, Fintype.card V ≤ 2 * G.degree v
  · exact dirac_isHamiltonian G (by have := h4.1; omega) hconn hdirac
  · push Not at hdirac
    rcases hdirac with ⟨v0, hv0⟩
    have hsparse : ∃ v : V, 2 * (G.neighborSet v).ncard < Fintype.card V :=
      ⟨v0, by rw [ncard_neighborSet_eq_degree]; exact hv0⟩
    have hcard9 : 9 ≤ Fintype.card V := by
      have := hdeg4 v0
      omega
    by_cases hmin4 : ∃ v : V, (G.neighborSet v).ncard = 4
    · exact h1 V G hL h4 hcard9 hclaw hncard4 hmin4 hsparse
    · push Not at hmin4
      have hncard5 : ∀ v : V, 5 ≤ (G.neighborSet v).ncard := fun v => by
        have hge := hncard4 v
        have hne := hmin4 v
        omega
      have hcard11 : 11 ≤ Fintype.card V := by
        have := hncard5 v0
        rw [ncard_neighborSet_eq_degree] at this
        omega
      exact h2 V G hL h4 hcard11 hclaw hncard5 hsparse

end OMA.R_opg_hamiltonian_cycles_in_line_graphs_R2
