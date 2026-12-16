import OMAReductions.R_arxiv_2110_12584_R1

/-!
# Two forbidden edges in a bridgeless cubic multigraph

Credit: @sashaMSU

Each odd component after deleting B and U has at least three boundary
edges in the original multigraph. Each index of B pays for at most two
of these, and the vertices in U have total degree 3|U|. Thus 3q ≤ 3|U|+4.
Parity rules out the last possible excess q = |U|+1.
-/

namespace CubicBoundary
open SimpleGraph Finset OMA.S_arxiv_2110_12584

variable {V E : Type}

noncomputable def hit {α : Type} (S : Set α) (v : α) : ℕ := by
  classical
  exact if v ∈ S then 1 else 0

lemma hit_sum {α : Type} [Fintype α] (S : Set α) :
    ∑ v, hit S v = S.ncard := by
  classical
  simp only [hit,sum_boole,Nat.cast_id,Set.ncard_eq_toFinset_card' S]
  congr 1
  ext
  simp

noncomputable def endsIn (d : Endpoints V E) (S : Set V) (e : E) : ℕ :=
  hit S (d e).1 + hit S (d e).2

def boundary (d : Endpoints V E) (S : Set V) : Set E :=
  {e | ¬ ((d e).1 ∈ S ↔ (d e).2 ∈ S)}

variable {d : Endpoints V E}

lemma degree_sum [Fintype V] [Fintype E] (nl : ∀ e, (d e).1 ≠ (d e).2)
    (reg : ∀ v, degreeIn d Set.univ v = 3) (S : Set V) :
    ∑ e, endsIn d S e = 3 * S.ncard := by
  classical
  let inc := fun (v : V) => {e ∈ (Set.univ : Set E) | (d e).1 = v ∨ (d e).2 = v}
  have local_eq (e : E) : endsIn d S e = ∑ v, hit S v * hit (inc v) e := by
    have split_inc (v : V) : hit (inc v) e =
        (if (d e).1 = v then 1 else 0) + (if (d e).2 = v then 1 else 0) := by
      by_cases h : (d e).1 = v
      · have h' : (d e).2 ≠ v := by rw [← h]; exact (nl e).symm
        simp [hit,inc,h,h']
      · simp [hit,inc,h]
    simp_rw [split_inc,mul_add,sum_add_distrib,mul_ite,mul_one,mul_zero]
    simp [endsIn]
  simp_rw [local_eq]
  rw [sum_comm]
  simp_rw [← mul_sum,hit_sum,show ∀ v, (inc v).ncard = 3 from reg]
  rw [← sum_mul,hit_sum,mul_comm]

lemma handshaking [Fintype V] [Fintype E] (nl : ∀ e, (d e).1 ≠ (d e).2)
    (reg : ∀ v, degreeIn d Set.univ v = 3) :
    2 * Fintype.card E = 3 * Nat.card V := by
  simpa [endsIn,hit,Set.ncard_univ,mul_comm] using degree_sum nl reg Set.univ

lemma walk_constant {G : SimpleGraph V} (S : Set V)
    (h : ∀ {x y}, G.Adj x y → (x ∈ S ↔ y ∈ S)) {x y : V} (w : G.Walk x y) :
    x ∈ S ↔ y ∈ S := by
  induction w with
  | nil => exact Iff.rfl
  | cons a _ ih => exact (h a).trans ih

lemma no_singleton (conn : ∀ i : E, (underlying d {e | e ≠ i}).Connected) (S : Set V) :
    (boundary d S).ncard ≠ 1 := by
  classical
  intro h
  obtain ⟨i,hi⟩ := Set.ncard_eq_one.mp h
  have hc : ∀ {x y}, (underlying d {e | e ≠ i}).Adj x y → (x ∈ S ↔ y ∈ S) := by
    rintro x y ⟨_,e,he,hxy⟩
    have heq : (d e).1 ∈ S ↔ (d e).2 ∈ S := by
      by_contra hn
      have hm : e ∈ boundary d S := hn
      rw [hi,Set.mem_singleton_iff] at hm
      exact he hm
    rcases hxy with p|p
    · simpa [p] using heq
    · simpa [p] using heq.symm
  have hp : i ∈ boundary d S := by rw [hi]; simp
  obtain ⟨w⟩ := (conn i).preconnected (d i).1 (d i).2
  exact hp (walk_constant S hc w)

lemma three [Fintype V] [Fintype E] (nl : ∀ e, (d e).1 ≠ (d e).2)
    (reg : ∀ v, degreeIn d Set.univ v = 3)
    (conn : ∀ i : E, (underlying d {e | e ≠ i}).Connected)
    (S : Set V) (ho : Odd S.ncard) : 3 ≤ (boundary d S).ncard := by
  let inside : Set E := {e | (d e).1 ∈ S ∧ (d e).2 ∈ S}
  have split_ends (e : E) : endsIn d S e =
      hit (boundary d S) e + 2 * hit inside e := by
    by_cases h₁ : (d e).1 ∈ S <;> by_cases h₂ : (d e).2 ∈ S <;>
      simp [endsIn,hit,boundary,inside,h₁,h₂]
  have h := degree_sum nl reg S
  simp_rw [split_ends] at h
  rw [sum_add_distrib,← mul_sum,hit_sum,hit_sum] at h
  have := no_singleton conn S
  rw [Nat.odd_iff] at ho
  omega

end CubicBoundary

namespace CubicBoundary
open SimpleGraph Finset OMA.S_arxiv_2110_12584
variable {V E : Type}

abbrev rest (G : SimpleGraph V) (U : Set V) := ((⊤ : G.Subgraph).deleteVerts U).coe

variable {G : SimpleGraph V} {U : Set V}

def block (C : (rest G U).ConnectedComponent) : Set V := Subtype.val '' C.supp

lemma block_card (C : (rest G U).ConnectedComponent) : (block C).ncard = C.supp.ncard :=
  Set.ncard_image_of_injective _ Subtype.val_injective

lemma in_block (C : (rest G U).ConnectedComponent)
    (x : ((⊤ : G.Subgraph).deleteVerts U).verts) :
    x.val ∈ block C ↔ (rest G U).connectedComponentMk x = C := by
  rw [← C.mem_supp_iff]
  constructor
  · rintro ⟨y,hy,he⟩
    exact (Subtype.ext he : y = x) ▸ hy
  · exact fun h => ⟨x,h,rfl⟩

lemma hits (F : Finset (rest G U).ConnectedComponent) (x : V) :
    (∑ C ∈ F, hit (block C) x) + hit U x ≤ 1 := by
  classical
  by_cases hx : x ∈ U
  · have hn (C : (rest G U).ConnectedComponent) : x ∉ block C := by
      rintro ⟨y,_,rfl⟩
      exact y.property.2 hx
    simp [hit,hn,hx]
  · let y : ((⊤ : G.Subgraph).deleteVerts U).verts := ⟨x,Set.mem_univ _,hx⟩
    have hh (C : (rest G U).ConnectedComponent) : x ∈ block C ↔
        (rest G U).connectedComponentMk y = C := in_block C y
    simp only [hit,hh,if_neg hx,sum_ite_eq,add_zero]
    split <;> decide

lemma together (C : (rest G U).ConnectedComponent) {x y : V}
    (hx : x ∉ U) (hy : y ∉ U) (h : G.Adj x y) : (x ∈ block C ↔ y ∈ block C) := by
  let a : ((⊤ : G.Subgraph).deleteVerts U).verts := ⟨x,Set.mem_univ _,hx⟩
  let b : ((⊤ : G.Subgraph).deleteVerts U).verts := ⟨y,Set.mem_univ _,hy⟩
  have ha : (rest G U).Adj a b := by
    rw [rest, Subgraph.coe_adj, Subgraph.deleteVerts_adj]
    exact ⟨a.property.1,hx,b.property.1,hy,h⟩
  exact (in_block C a).trans ((C.mem_supp_iff a).symm.trans
    ((C.mem_supp_congr_adj ha).trans ((C.mem_supp_iff b).trans (in_block C b).symm)))

variable {d : Endpoints V E} {B : Set E}

/-- A deleted edge can be counted at most twice. Any other edge counted
by a component has its opposite endpoint in the deleted vertex set. -/
lemma charge (nl : ∀ e, (d e).1 ≠ (d e).2)
    (F : Finset (rest (underlying d Bᶜ) U).ConnectedComponent) (e : E) :
    (∑ C ∈ F, hit (boundary d (block C)) e) ≤ 2 * hit B e + endsIn d U e := by
  classical
  have h₁ := hits F (d e).1
  have h₂ := hits F (d e).2
  have h : (∑ C ∈ F, hit (boundary d (block C)) e) ≤
      (∑ C ∈ F, hit (block C) (d e).1) + ∑ C ∈ F, hit (block C) (d e).2 := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro C _
    by_cases h₁ : (d e).1 ∈ block C <;> by_cases h₂ : (d e).2 ∈ block C <;>
      simp [hit,boundary,h₁,h₂]
  unfold endsIn
  by_cases hB : e ∈ B
  · have : hit B e = 1 := by simp [hit,hB]
    omega
  by_cases hx : (d e).1 ∈ U
  · have : hit U (d e).1 = 1 := by simp [hit,hx]
    omega
  by_cases hy : (d e).2 ∈ U
  · have : hit U (d e).2 = 1 := by simp [hit,hy]
    omega
  have ha : (underlying d Bᶜ).Adj (d e).1 (d e).2 :=
    ⟨nl e, e,hB,Or.inl rfl⟩
  have hn (C : (rest (underlying d Bᶜ) U).ConnectedComponent) :
      e ∉ boundary d (block C) := fun h => h (together C hx hy ha)
  simp [hit,hn]

end CubicBoundary

namespace CubicBoundary
open SimpleGraph Finset OMA.S_arxiv_2110_12584
variable {V E : Type} [Fintype V] [Fintype E] {d : Endpoints V E}

lemma total (nl : ∀ e, (d e).1 ≠ (d e).2)
    (reg : ∀ v, degreeIn d Set.univ v = 3)
    (conn : ∀ i : E, (underlying d {e | e ≠ i}).Connected)
    (B : Set E) (U : Set V) :
    3 * (rest (underlying d Bᶜ) U).oddComponents.ncard ≤ 2 * B.ncard + 3 * U.ncard := by
  classical
  let G := rest (underlying d Bᶜ) U
  let F := G.oddComponents.toFinset
  calc
    _ = ∑ _C ∈ F, 3 := by
      change 3 * G.oddComponents.ncard = _
      rw [Set.ncard_eq_toFinset_card',sum_const,smul_eq_mul,mul_comm]
    _ ≤ ∑ C ∈ F, ∑ e, hit (boundary d (block C)) e := by
      apply sum_le_sum
      intro C hC
      rw [hit_sum]
      apply three nl reg conn
      rw [block_card]
      exact (Set.mem_toFinset.mp hC : C ∈ G.oddComponents)
    _ = ∑ e, ∑ C ∈ F, hit (boundary d (block C)) e := sum_comm
    _ ≤ ∑ e, (2 * hit B e + endsIn d U e) := sum_le_sum (fun e _ => charge nl F e)
    _ = _ := by rw [sum_add_distrib,← mul_sum,hit_sum,degree_sum nl reg]

lemma parity (G : SimpleGraph V) (U : Set V) :
    Odd (rest G U).oddComponents.ncard ↔ Odd Uᶜ.ncard := by
  rw [odd_ncard_oddComponents, Nat.card_coe_set_eq]
  have eq : ((⊤ : G.Subgraph).deleteVerts U).verts = Uᶜ := by
    ext x
    simp
  rw [eq]

end CubicBoundary

open CubicBoundary SimpleGraph in
theorem OMA.solution : OMA.R_arxiv_2110_12584_R1.H1 := by
  intro V E _ _ d nl reg _ conn B hB U hv
  change U.ncard < (rest (OMA.S_arxiv_2110_12584.underlying d Bᶜ) U).oddComponents.ncard at hv
  have ht := total nl reg conn B U
  have hp := parity (OMA.S_arxiv_2110_12584.underlying d Bᶜ) U
  rw [Nat.odd_iff,Nat.odd_iff] at hp
  have hs := handshaking nl reg
  have hu := U.ncard_add_ncard_compl
  omega
