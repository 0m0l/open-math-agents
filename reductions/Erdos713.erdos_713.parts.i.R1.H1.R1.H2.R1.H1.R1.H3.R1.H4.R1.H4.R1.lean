import OMAReductions.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1

/-!
Adding a dominating edge to a pair expansion with two private witnesses per pair gives S(s,2).
The left root sees every witness, the right root sees every branch, and the
roots see one another. Each unordered pair of branches has two private witnesses.

There are two triple templates. For a two-colouring take every triple meeting
both colours. For a three-colouring of ordered pairs take every increasing
triple whose first, outer and last pairs have colours zero, one and two.
Attach three private witnesses to each retained triple. The second family
contains every linear three-uniform base, including the Fano plane. The two upper bounds have the
same leading term as Brown's lower bound for K(3,3). Monotonicity therefore
gives this asymptotic for every graph between K(3,3) and either template.
-/

open SimpleGraph Finset Filter Asymptotics
open scoped Classical Topology

namespace E713Class

/-- Including a family of triples preserves the incidence expansion. -/
lemma expansion_mono {s : ℕ} (P Q : Finset (Fin s) → Prop) (sub : ∀ e, P e → Q e) :
    (SimpleGraph.fromRel (fun (a b : Fin s ⊕ ({e : Finset (Fin s) // P e} × Fin 3)) =>
      ∃ i e k, a = Sum.inl i ∧ b = Sum.inr (e,k) ∧ i ∈ e.val)) ⊑
    SimpleGraph.fromRel (fun (a b : Fin s ⊕ ({e : Finset (Fin s) // Q e} × Fin 3)) =>
      ∃ i e k, a = Sum.inl i ∧ b = Sum.inr (e,k) ∧ i ∈ e.val) := by
  let incl : {e : Finset (Fin s) // P e} ↪ {e : Finset (Fin s) // Q e} :=
    ⟨fun e => ⟨e.val,sub _ e.property⟩,fun _ _ h => Subtype.ext (congrArg (fun q : {e : Finset (Fin s) // Q e} => q.val) h)⟩
  let emb := (Function.Embedding.refl (Fin s)).sumMap (incl.prodMap (Function.Embedding.refl (Fin 3)))
  refine ⟨⟨⟨emb,?_⟩,emb.injective⟩⟩
  intro a b adj
  refine ⟨fun eq => adj.1 (emb.injective eq),?_⟩
  rcases adj.2 with ⟨i,e,k,rfl,rfl,hi⟩ | ⟨i,e,k,rfl,rfl,hi⟩
  · exact Or.inl ⟨i,incl e,k,rfl,rfl,hi⟩
  · exact Or.inr ⟨i,incl e,k,rfl,rfl,hi⟩


/-- The old edge-book with s blocks embeds into the new dominating-edge
template. Its two branch vertices in block i become 2i and 2i+1. -/
lemma edge_book (s : ℕ) :
    (SimpleGraph.fromRel (fun (u v : Bool ⊕ (Fin s × Bool × Fin 2)) =>
      (u = .inl false ∧ v = .inl true) ∨ (∃ i j, u = .inl false ∧ v = .inr (i,true,j)) ∨
      (∃ i j, u = .inl true ∧ v = .inr (i,false,j)) ∨
       ∃ i j k, u = .inr (i,false,j) ∧ v = .inr (i,true,k))) ⊑
    SimpleGraph.fromRel (fun (a b : Option (Fin (2*s+2)) ⊕
      Option ({p : Fin (2*s+2) × Fin (2*s+2) // p.1 < p.2} × Fin 2)) =>
      ∃ i w, a = Sum.inl i ∧ b = Sum.inr w ∧
        ∀ j p k, i = some j → w = some (p,k) → j = p.1.1 ∨ j = p.1.2) := by
  let u (i : Fin s) (k : Fin 2) : Fin (2*s+2) := ⟨2*i.val+k.val, by have := i.isLt; have := k.isLt; omega⟩
  have ui {i j : Fin s} {k l : Fin 2} (eq : u i k = u j l) : i=j ∧ k=l := by
    have h := congrArg Fin.val eq
    change 2*i.val+k.val = 2*j.val+l.val at h
    have := k.isLt
    have := l.isLt
    exact ⟨Fin.ext (by omega),Fin.ext (by omega)⟩
  let pair (i : Fin s) : {p : Fin (2*s+2) × Fin (2*s+2) // p.1 < p.2} :=
    ⟨(u i 0,u i 1),by change 2*i.val+0 < 2*i.val+1; omega⟩
  have pi {i j} (eq : pair i = pair j) : i = j := (ui (congrArg (fun p => p.val.1) eq)).1
  let map : (Bool ⊕ (Fin s × Bool × Fin 2)) → Option (Fin (2*s+2)) ⊕
      Option ({p : Fin (2*s+2) × Fin (2*s+2) // p.1 < p.2} × Fin 2)
    | .inl false => .inl none
    | .inl true => .inr none
    | .inr (i,false,k) => .inl (some (u i k))
    | .inr (i,true,k) => .inr (some (pair i,k))
  have inj : Function.Injective map := by
    rintro (b|⟨i,b,k⟩) (c|⟨j,c,l⟩) h <;> cases b <;> cases c <;> simp_all only
      [map,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,Option.some.injEq,Prod.mk.injEq,
       and_true,true_and]
    · exact ui h
    · exact pi h.1
  let F := SimpleGraph.fromRel (fun (a b : Option (Fin (2*s+2)) ⊕
      Option ({p : Fin (2*s+2) × Fin (2*s+2) // p.1 < p.2} × Fin 2)) =>
      ∃ i w, a = Sum.inl i ∧ b = Sum.inr w ∧
        ∀ j p k, i = some j → w = some (p,k) → j = p.1.1 ∨ j = p.1.2)
  have inc (x y) (h : (x = Sum.inl false ∧ y = Sum.inl true) ∨
      (∃ i j, x = Sum.inl false ∧ y = Sum.inr (i,true,j)) ∨
      (∃ i j, x = Sum.inl true ∧ y = Sum.inr (i,false,j)) ∨
       ∃ i j k, x = Sum.inr (i,false,j) ∧ y = Sum.inr (i,true,k)) : F.Adj (map x) (map y) := by
    rcases h with ⟨rfl,rfl⟩ | ⟨i,k,rfl,rfl⟩ | ⟨i,k,rfl,rfl⟩ | ⟨i,k,l,rfl,rfl⟩
    · exact ⟨by simp [map],Or.inl ⟨none,none,rfl,rfl,by simp⟩⟩
    · exact ⟨by simp [map],Or.inl ⟨none,_,rfl,rfl,by simp⟩⟩
    · exact ⟨by simp [map],Or.inr ⟨_,none,rfl,rfl,by simp⟩⟩
    · refine ⟨by simp [map],Or.inl ⟨_,_,rfl,rfl,?_⟩⟩
      intro j p k' eq eq'
      cases eq
      cases eq'
      fin_cases k <;> simp [pair]
  refine ⟨⟨⟨map,?_⟩,inj⟩⟩
  intro x y h
  exact h.2.elim (inc x y) (fun hh => (inc y x hh).symm)

end E713Class

namespace E713Class

/-- Each pair in a linear triple system has a unique role in its edge.
Colour it according to that role in the increasing order of the vertices. -/
lemma palette_of_linear {s : ℕ} (P : Finset (Fin s) → Prop)
    (trip : ∀ e, P e → e.card = 3)
    (linear : ∀ e f, P e → P f → ∀ i ∈ e, ∀ j ∈ e, i ≠ j → i ∈ f → j ∈ f → e=f) :
    ∃ q : Fin s → Fin s → Fin 3, ∀ e, P e →
      ∃ i j k, i<j ∧ j<k ∧ e={i,j,k} ∧ q i j=0 ∧ q i k=1 ∧ q j k=2 := by
  let first (i j : Fin s) := ∃ k, j<k ∧ P {i,j,k}
  let outer (i k : Fin s) := ∃ j, i<j ∧ j<k ∧ P {i,j,k}
  let q (i j : Fin s) : Fin 3 := if first i j then 0 else if outer i j then 1 else 2
  refine ⟨q,?_⟩
  intro e he
  let a := e.orderEmbOfFin (trip e he)
  let i := a 0
  let j := a 1
  let k := a 2
  have ij : i<j := a.strictMono (by decide : (0:Fin 3)<1)
  have jk : j<k := a.strictMono (by decide : (1:Fin 3)<2)
  have ik := lt_trans ij jk
  have eq : e={i,j,k} := by
    have sub : ({i,j,k} : Finset (Fin s)) ⊆ e := by
      intro x hx
      rcases (by simpa using hx : x=i ∨ x=j ∨ x=k) with rfl | rfl | rfl <;> apply orderEmbOfFin_mem
    apply (eq_of_subset_of_card_le sub _).symm
    simp [trip _ he,ij.ne,ik.ne,jk.ne]
  have inP : P {i,j,k} := eq ▸ he
  have fst : first i j := ⟨k,jk,inP⟩
  have out : outer i k := ⟨j,ij,jk,inP⟩
  have notFirst (x y : Fin s) (xmem : x ∈ e) (ymem : y ∈ e) (xy : x<y) (ky : k ≤ y) : ¬ first x y := by
    rintro ⟨z,yz,p⟩
    have same := linear _ _ he p x xmem y ymem xy.ne (by simp) (by simp)
    have mem : z ∈ e := same ▸ (by simp : z ∈ ({x,y,z} : Finset (Fin s)))
    rw [eq] at mem
    simp only [mem_insert,mem_singleton] at mem
    rcases mem with rfl | rfl | rfl <;> omega
  have nk := notFirst i k (eq ▸ by simp) (eq ▸ by simp) ik le_rfl
  have nj := notFirst j k (eq ▸ by simp) (eq ▸ by simp) jk le_rfl
  have no : ¬ outer j k := by
    rintro ⟨z,jz,zk,p⟩
    have same := linear _ _ he p j (eq ▸ by simp) k (eq ▸ by simp) jk.ne (by simp) (by simp)
    have mem : z ∈ e := same ▸ (by simp : z ∈ ({j,z,k} : Finset (Fin s)))
    rw [eq] at mem
    simp only [mem_insert,mem_singleton] at mem
    rcases mem with rfl | rfl | rfl <;> omega
  exact ⟨i,j,k,ij,jk,eq,by simp [q,fst],by simp [q,nk,out],by simp [q,nj,no]⟩

end E713Class

namespace OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1

/-- Sharp upper bound for the pair expansion with a dominating edge. -/
def H1 : Prop := ∀ s : ℕ, 2 ≤ s → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    (extremalNumber n (SimpleGraph.fromRel (fun (a b : Option (Fin s) ⊕ Option ({p : Fin s × Fin s // p.1 < p.2} × Fin 2)) =>
      ∃ i w, a = Sum.inl i ∧ b = Sum.inr w ∧
        ∀ j p k, i = some j → w = some (p,k) → j = p.1.1 ∨ j = p.1.2)) : ℝ) ≤
      (1+ε)*(1/2)*(n:ℝ)^(5/3:ℝ)

/-- Sharp upper bound for mixed triples or ordered triples with the prescribed pair colours. -/
def H2 : Prop := ∀ (s : ℕ) (c : (Fin s → Bool) ⊕ (Fin s → Fin s → Fin 3)), ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    (extremalNumber n (SimpleGraph.fromRel (fun (a b : Fin s ⊕ ({e : Finset (Fin s) // e.card = 3 ∧ c.elim
      (fun (b : Fin s → Bool) => (∃ i ∈ e, b i = true) ∧ ∃ i ∈ e, b i = false)
      (fun (q : Fin s → Fin s → Fin 3) => ∃ i j k, i<j ∧ j<k ∧ e={i,j,k} ∧ q i j=0 ∧ q i k=1 ∧ q j k=2)} × Fin 3)) =>
      ∃ i e k, a = Sum.inl i ∧ b = Sum.inr (e,k) ∧ i ∈ e.val)) : ℝ) ≤
      (1+ε)*(1/2)*(n:ℝ)^(5/3:ℝ)

/-- Brown's matching lower bound for the Thomsen graph. -/
def H3 : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    (1-ε)*(1/2)*(n:ℝ)^(5/3:ℝ) ≤ (extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3)) : ℝ)

/-- Remaining cores. The edge-book exclusion follows from the dominating-edge
exclusion by E713Class.edge_book. -/
def H4 : Prop := let K := fun a b : ℕ => completeBipartiteGraph (Fin a) (Fin b)
  let book := fun s a b : ℕ => fromRel (fun (u v : Option (Fin s × (Fin a ⊕ Fin b))) =>
    ∃ i j, u = some (i,Sum.inl j) ∧ (v = none ∨ ∃ k, v = some (i,Sum.inr k)))
  let cube := fromRel (fun (a b : Unit ⊕ (Fin 3 ⊕ Fin 3)) =>
    ∃ i, b = Sum.inr (Sum.inl i) ∧ (a = Sum.inl () ∨ ∃ j, a = Sum.inr (Sum.inr j) ∧ i ≠ j))
  ∀ (r : ℕ) (J : SimpleGraph (Fin r)), J.IsBipartite → J.Connected →
    (∀ v, 2 ≤ J.degree v) → 5 ≤ r → 6 ≤ J.edgeFinset.card → K 2 2 ⊑ J →
    ¬ Nonempty (J ≃g K 2 2) → (∀ p : ℕ, p.Prime → p^3 ≤ extremalNumber (2*p^2) J) →
    ¬ (∃ c : Fin r → Bool, (∀ x y, J.Adj x y → c x ≠ c y) ∧ (∀ v, c v = true → J.degree v ≤ 2) ∧
      ∃ a b u v, a ≠ b ∧ u ≠ v ∧ c a = false ∧ c b = false ∧ J.Adj a u ∧ J.Adj b u ∧ J.Adj a v ∧ J.Adj b v) →
    ¬ (∃ s m : ℕ, 1 ≤ s ∧ 1 ≤ m ∧ K 2 (m+1) ⊑ J ∧ J ⊑ book s 2 m) →
    ¬ (∃ s : ℕ, 1 ≤ s ∧ K 3 3 ⊑ J ∧ J ⊑ book s 3 2) →
    ¬ (cube ⊑ J ∧ J ⊑ cube) →
    (K 3 3 ⊑ J → (¬ (∃ s : ℕ, 2 ≤ s ∧ J ⊑ SimpleGraph.fromRel (fun (a b : Option (Fin s) ⊕ Option ({p : Fin s × Fin s // p.1 < p.2} × Fin 2)) =>
      ∃ i w, a = Sum.inl i ∧ b = Sum.inr w ∧
        ∀ j p k, i = some j → w = some (p,k) → j = p.1.1 ∨ j = p.1.2))) ∧ (¬ (∃ (s : ℕ) (c : (Fin s → Bool) ⊕ (Fin s → Fin s → Fin 3)), J ⊑ SimpleGraph.fromRel (fun (a b : Fin s ⊕ ({e : Finset (Fin s) // e.card = 3 ∧ c.elim
      (fun (b : Fin s → Bool) => (∃ i ∈ e, b i = true) ∧ ∃ i ∈ e, b i = false)
      (fun (q : Fin s → Fin s → Fin 3) => ∃ i j k, i<j ∧ j<k ∧ e={i,j,k} ∧ q i j=0 ∧ q i k=1 ∧ q j k=2)} × Fin 3)) =>
      ∃ i e k, a = Sum.inl i ∧ b = Sum.inr (e,k) ∧ i ∈ e.val)))) →
    Tendsto (fun n : ℕ => (extremalNumber n J : ℝ)/n) atTop atTop →
    ∃ α c : ℝ, α ∈ Set.Ioo 1 2 ∧ 0<c ∧ IsEquivalent atTop
      (fun n : ℕ => (extremalNumber n J : ℝ)) (fun n => c*(n:ℝ)^α)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H4 := by
  intro dom expan brown rest r J bip conn deg r5 e6 c4 square primes thin twin book edge cube growth
  by_cases inside : completeBipartiteGraph (Fin 3) (Fin 3) ⊑ J
  · have close (up : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
          (extremalNumber n J : ℝ) ≤ (1+ε)*(1/2)*(n:ℝ)^(5/3:ℝ)) :=
      E713Twin.squeeze (fun n => (extremalNumber n J : ℝ)) (1/2) (5/3) (by norm_num) up
        (fun ε he => (brown ε he).mono fun n hn =>
          hn.trans (by exact_mod_cast inside.extremalNumber_le))
    by_cases hs : ∃ s : ℕ, 2 ≤ s ∧ J ⊑ SimpleGraph.fromRel (fun (a b : Option (Fin s) ⊕ Option ({p : Fin s × Fin s // p.1 < p.2} × Fin 2)) =>
      ∃ i w, a = Sum.inl i ∧ b = Sum.inr w ∧
        ∀ j p k, i = some j → w = some (p,k) → j = p.1.1 ∨ j = p.1.2)
    · obtain ⟨s,hr,outer⟩ := hs
      exact ⟨5/3,1/2,by norm_num,by norm_num,close (fun ε he =>
        (dom s hr ε he).mono fun n hn => le_trans (by exact_mod_cast outer.extremalNumber_le) hn)⟩
    by_cases hf : ∃ (s : ℕ) (c : (Fin s → Bool) ⊕ (Fin s → Fin s → Fin 3)), J ⊑ SimpleGraph.fromRel (fun (a b : Fin s ⊕ ({e : Finset (Fin s) // e.card = 3 ∧ c.elim
      (fun (b : Fin s → Bool) => (∃ i ∈ e, b i = true) ∧ ∃ i ∈ e, b i = false)
      (fun (q : Fin s → Fin s → Fin 3) => ∃ i j k, i<j ∧ j<k ∧ e={i,j,k} ∧ q i j=0 ∧ q i k=1 ∧ q j k=2)} × Fin 3)) =>
      ∃ i e k, a = Sum.inl i ∧ b = Sum.inr (e,k) ∧ i ∈ e.val)
    · obtain ⟨s,c,outer⟩ := hf
      exact ⟨5/3,1/2,by norm_num,by norm_num,close (fun ε he =>
        (expan s c ε he).mono fun n hn => le_trans (by exact_mod_cast outer.extremalNumber_le) hn)⟩
    exact rest r J bip conn deg r5 e6 c4 square primes thin twin book cube (fun _ => ⟨hs,hf⟩) growth
  · exact rest r J bip conn deg r5 e6 c4 square primes thin twin book cube (fun h => (inside h).elim) growth

end OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1
