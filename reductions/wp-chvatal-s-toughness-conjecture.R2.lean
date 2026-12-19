import OMAStatements.S_wp_chvatal_s_toughness_conjecture
import Mathlib

namespace OMA.R_wp_chvatal_s_toughness_conjecture_R2

open OMA.S_wp_chvatal_s_toughness_conjecture

/-- Even-order sparse large-order tough graphs: there exists `t > 0` such that every connected
`t`-tough graph on an even number `n > 4t` (`n ≥ 3`) of vertices with minimum degree `≥ 2t`
and at least one vertex of degree `< n/2` is Hamiltonian. -/
def H1 : Prop :=
  ∃ t : ℝ, 0 < t ∧
    ∀ (n : ℕ), 3 ≤ n → n % 2 = 0 → 4 * t < (n : ℝ) →
      ∀ G : SimpleGraph (Fin n), IsTough G t → G.Connected →
        (∀ v : Fin n, 2 * t ≤ ((G.neighborSet v).ncard : ℝ)) →
        (∃ v : Fin n, 2 * (G.neighborSet v).ncard < n) →
        G.IsHamiltonian

/-- Odd-order sparse large-order tough graphs: there exists `t > 0` such that every connected
`t`-tough graph on an odd number `n > 4t` (`n ≥ 3`) of vertices with minimum degree `≥ 2t`
and at least one vertex of degree `< n/2` is Hamiltonian. -/
def H2 : Prop :=
  ∃ t : ℝ, 0 < t ∧
    ∀ (n : ℕ), 3 ≤ n → n % 2 = 1 → 4 * t < (n : ℝ) →
      ∀ G : SimpleGraph (Fin n), IsTough G t → G.Connected →
        (∀ v : Fin n, 2 * t ≤ ((G.neighborSet v).ncard : ℝ)) →
        (∃ v : Fin n, 2 * (G.neighborSet v).ncard < n) →
        G.IsHamiltonian

section

/-- Monotonicity of toughness: if `t₁ ≤ t₂` and `G` is `t₂`-tough, then `G` is `t₁`-tough. -/
private lemma isTough_mono {n : ℕ} {G : SimpleGraph (Fin n)} {t₁ t₂ : ℝ}
    (hle : t₁ ≤ t₂) (h : IsTough G t₂) : IsTough G t₁ := by
  intro s
  dsimp only
  intro hcomp
  have h2 := h s hcomp
  have hnn : (0 : ℝ) ≤ (Nat.card (G.induce {v | v ∉ s}).ConnectedComponent : ℝ) :=
    Nat.cast_nonneg _
  exact le_trans (mul_le_mul_of_nonneg_right hle hnn) h2

/-- Every `t`-tough graph (`t > 0`) on `n ≥ 1` vertices is connected. -/
private lemma connected_of_isTough {n : ℕ} (hn : 1 ≤ n) {G : SimpleGraph (Fin n)} {t : ℝ}
    (ht : 0 < t) (htough : IsTough G t) : G.Connected := by
  have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hcard_le1 : Nat.card (G.induce {v : Fin n | v ∉ (∅ : Finset (Fin n))}).ConnectedComponent ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have h1 := htough ∅ hgt
    have hcomp_pos : (0 : ℝ) < (Nat.card (G.induce {v : Fin n | v ∉ (∅ : Finset (Fin n))}).ConnectedComponent : ℝ) := by
      have : 0 < Nat.card (G.induce {v : Fin n | v ∉ (∅ : Finset (Fin n))}).ConnectedComponent := by omega
      exact_mod_cast this
    have h0 : ((∅ : Finset (Fin n)).card : ℝ) = 0 := by simp
    rw [h0] at h1
    exact not_lt_of_ge h1 (mul_pos ht hcomp_pos)
  have hsub : Subsingleton (G.induce {v : Fin n | v ∉ (∅ : Finset (Fin n))}).ConnectedComponent :=
    (Finite.card_le_one_iff_subsingleton).mp hcard_le1
  refine ⟨fun u v => ?_⟩
  have hu : u ∈ {x : Fin n | x ∉ (∅ : Finset (Fin n))} := by simp
  have hv : v ∈ {x : Fin n | x ∉ (∅ : Finset (Fin n))} := by simp
  have heq :
      (G.induce {x : Fin n | x ∉ (∅ : Finset (Fin n))}).connectedComponentMk ⟨u, hu⟩ =
      (G.induce {x : Fin n | x ∉ (∅ : Finset (Fin n))}).connectedComponentMk ⟨v, hv⟩ :=
    Subsingleton.elim _ _
  have hreach := SimpleGraph.ConnectedComponent.exact heq
  rcases hreach with ⟨w⟩
  exact ⟨w.map (SimpleGraph.Embedding.induce _).toHom⟩

/-- Chvátal's toughness-degree bound: in a `t`-tough graph (`t > 0`), any vertex `v` having at least
one non-neighbor `u ≠ v` satisfies `2 * t ≤ G.degree v`. -/
private lemma two_mul_tough_le_degree_of_nonadj {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {t : ℝ} (htough : IsTough G t)
    {v u : Fin n} (hne : u ≠ v) (hnadj : ¬ G.Adj v u) :
    2 * t ≤ (G.degree v : ℝ) := by
  let s : Finset (Fin n) := G.neighborFinset v
  have hv_not : v ∉ s := by simp [s, SimpleGraph.mem_neighborFinset]
  have hu_not : u ∉ s := by simpa [s, SimpleGraph.mem_neighborFinset] using hnadj
  let H := G.induce {x : Fin n | x ∉ s}
  have hne_comp : H.connectedComponentMk ⟨v, hv_not⟩ ≠ H.connectedComponentMk ⟨u, hu_not⟩ := by
    intro heq
    rcases SimpleGraph.ConnectedComponent.exact heq with ⟨w⟩
    cases w with
    | nil => exact hne rfl
    | @cons _ x _ hadj _ =>
      have hx_not : x.1 ∉ s := x.2
      exact hx_not ((SimpleGraph.mem_neighborFinset G v x.1).mpr hadj)
  have hgt1 : 1 < Nat.card H.ConnectedComponent := by
    have hnot_sub : ¬ Subsingleton H.ConnectedComponent := by
      intro hsub
      exact hne_comp (Subsingleton.elim _ _)
    have hnot_le1 : ¬ Nat.card H.ConnectedComponent ≤ 1 := by
      intro hle
      exact hnot_sub ((Finite.card_le_one_iff_subsingleton).mp hle)
    omega
  have hbound := htough s hgt1
  have hcomp_ge2 : (2 : ℝ) ≤ (Nat.card H.ConnectedComponent : ℝ) := by
    have : 2 ≤ Nat.card H.ConnectedComponent := by omega
    exact_mod_cast this
  have hscard : (s.card : ℝ) = (G.degree v : ℝ) := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
  rw [hscard] at hbound
  by_cases ht0 : 0 ≤ t
  · calc
      2 * t = t * 2 := mul_comm 2 t
      _ ≤ t * (Nat.card H.ConnectedComponent : ℝ) := mul_le_mul_of_nonneg_left hcomp_ge2 ht0
      _ ≤ (G.degree v : ℝ) := hbound
  · have htneg : t ≤ 0 := le_of_not_ge ht0
    have h2nn : (0 : ℝ) ≤ 2 := by exact_mod_cast (Nat.zero_le 2)
    have h2tle0 : 2 * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h2nn htneg
    exact le_trans h2tle0 (Nat.cast_nonneg _)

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

/-- If a vertex `v` in `Fin n` has `G.degree v < n - 1`, it has a non-neighbor `u ≠ v`. -/
private lemma exists_nonadj_of_deg_lt {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {v : Fin n} (hlt : G.degree v < n - 1) : ∃ u : Fin n, u ≠ v ∧ ¬ G.Adj v u := by
  let S : Finset (Fin n) := insert v (G.neighborFinset v)
  have hv_not : v ∉ G.neighborFinset v := by simp [SimpleGraph.mem_neighborFinset]
  have hcard : S.card < n := by
    rw [Finset.card_insert_of_notMem hv_not, SimpleGraph.card_neighborFinset_eq_degree]
    omega
  have hne : S ≠ Finset.univ := by
    intro h; rw [h, Finset.card_univ, Fintype.card_fin] at hcard; omega
  have hex : ∃ u : Fin n, u ∉ S := by
    by_contra hall
    push Not at hall
    apply hne
    ext u
    simp [hall u]
  rcases hex with ⟨u, hu⟩
  refine ⟨u, fun h => hu (h ▸ Finset.mem_insert_self v _), fun hadj => hu ?_⟩
  exact Finset.mem_insert_of_mem ((SimpleGraph.mem_neighborFinset G v u).mpr hadj)

end

theorem main : H1 → H2 → type_of% @OMA.S_wp_chvatal_s_toughness_conjecture.main := by
  classical
  rintro ⟨t₁, ht₁_pos, h1⟩ ⟨t₂, ht₂_pos, h2⟩
  let t : ℝ := max t₁ t₂
  have ht_pos : 0 < t := lt_of_lt_of_le ht₁_pos (le_max_left t₁ t₂)
  refine ⟨t, ht_pos, ?_⟩
  intro n hn G htough
  have hconn := connected_of_isTough (by omega) ht_pos htough
  by_cases hdirac : ∀ v : Fin n, n ≤ 2 * G.degree v
  · exact dirac_isHamiltonian G (by simpa using hn) hconn (by simpa using hdirac)
  · push Not at hdirac
    rcases hdirac with ⟨v0, hv0⟩
    have hv0_lt : G.degree v0 < n - 1 := by omega
    rcases exists_nonadj_of_deg_lt hv0_lt with ⟨u0, hu0_ne, hu0_nadj⟩
    have h2t_v0 : 2 * t ≤ (G.degree v0 : ℝ) :=
      two_mul_tough_le_degree_of_nonadj htough hu0_ne hu0_nadj
    have h2nn : (0 : ℝ) ≤ 2 := by exact_mod_cast (Nat.zero_le 2)
    have h4nn : (0 : ℝ) ≤ 4 := by exact_mod_cast (Nat.zero_le 4)
    have h22 : (2 : ℝ) * 2 = 4 := by exact_mod_cast (rfl : 2 * 2 = 4)
    have h4t_lt : 4 * t < (n : ℝ) := by
      have hv0_real : 2 * (G.degree v0 : ℝ) < (n : ℝ) := by exact_mod_cast hv0
      have h4le : 4 * t ≤ 2 * (G.degree v0 : ℝ) := by
        calc
          4 * t = 2 * (2 * t) := by rw [← mul_assoc, h22]
          _ ≤ 2 * (G.degree v0 : ℝ) := mul_le_mul_of_nonneg_left h2t_v0 h2nn
      exact lt_of_le_of_lt h4le hv0_real
    have hdeg_all : ∀ v : Fin n, 2 * t ≤ ((G.neighborSet v).ncard : ℝ) := by
      intro v
      rw [ncard_neighborSet_eq_degree]
      by_cases hv_lt : G.degree v < n - 1
      · rcases exists_nonadj_of_deg_lt hv_lt with ⟨u, hu_ne, hu_nadj⟩
        exact two_mul_tough_le_degree_of_nonadj htough hu_ne hu_nadj
      · have hge : n - 1 ≤ G.degree v := by omega
        have hge_r : ((n - 1 : ℕ) : ℝ) ≤ (G.degree v : ℝ) := by exact_mod_cast hge
        have h2le : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by
          have : n ≤ 2 * (n - 1) := by omega
          exact_mod_cast this
        have h4lt2 : 2 * (2 * t) < 2 * ((n - 1 : ℕ) : ℝ) := by
          have h4eq : 2 * (2 * t) = 4 * t := by rw [← mul_assoc, h22]
          rw [h4eq]
          exact lt_of_lt_of_le h4t_lt h2le
        have h2t_lt : 2 * t < ((n - 1 : ℕ) : ℝ) := lt_of_mul_lt_mul_left h4lt2 h2nn
        exact le_trans (le_of_lt h2t_lt) hge_r
    have hsparse : ∃ v : Fin n, 2 * (G.neighborSet v).ncard < n :=
      ⟨v0, by rw [ncard_neighborSet_eq_degree]; exact hv0⟩
    by_cases hev : n % 2 = 0
    · have ht1_le : t₁ ≤ t := le_max_left t₁ t₂
      have h4t1 : 4 * t₁ < (n : ℝ) :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left ht1_le h4nn) h4t_lt
      exact h1 n hn hev h4t1 G (isTough_mono ht1_le htough) hconn
        (fun v => le_trans (mul_le_mul_of_nonneg_left ht1_le h2nn) (hdeg_all v)) hsparse
    · have hodd : n % 2 = 1 := by omega
      have ht2_le : t₂ ≤ t := le_max_right t₁ t₂
      have h4t2 : 4 * t₂ < (n : ℝ) :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left ht2_le h4nn) h4t_lt
      exact h2 n hn hodd h4t2 G (isTough_mono ht2_le htough) hconn
        (fun v => le_trans (mul_le_mul_of_nonneg_left ht2_le h2nn) (hdeg_all v)) hsparse

end OMA.R_wp_chvatal_s_toughness_conjecture_R2
