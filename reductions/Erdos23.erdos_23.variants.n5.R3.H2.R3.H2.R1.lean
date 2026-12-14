import OMAReductions.R_Erdos23_erdos_23_variants_n5_R3_H2_R3

/-! Reduction of Erdos 23 H2 into the 23-vertex classification and the dense triangle-free case. -/

open Finset
open scoped BigOperators

namespace OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R3_H2_R1


set_option maxHeartbeats 1600000 in
theorem pair_budget
    (D : (Fin 25) → ℕ)
    (W : (Fin 25) → (Fin 25) → ℕ)
    (row : ∀ i, (∑ j,W i j)=D i)
    (diag : ∀ i,W i i=0)
    (bits : ∀ i j,W i j=1 ∨ W i j=0)
    (total : (∑ i,D i)≤198) :
    ∃ x y : (Fin 25), x≠y ∧
      D x / 2 + (D y-W x y)/2 ≤ 6 := by

  classical

  have cardE (x : (Fin 25)) :
      (univ.erase x : Finset (Fin 25)).card=24 := by
    simp

  have eraseEq (x : (Fin 25)) :
      (∑ i ∈ univ.erase x,D i)+D x =
        ∑ i,D i :=
    sum_erase_add univ D (mem_univ x)

  by_cases hp : ∃ x y : (Fin 25),
    x≠y ∧ D x≤7 ∧ D y≤7

  · obtain ⟨x,y,hxy,hx,hy⟩ := hp
    refine ⟨x,y,hxy,?_⟩
    omega

  have ex : ∃ x : (Fin 25), D x≤7 := by
    by_contra! h
    have hh := sum_le_sum
      (s := (univ : Finset (Fin 25)))
      (f := fun _ => (8:ℕ))
      (g := D)
      (fun i _ => by have hi := h i; omega)
    have hh' : 200≤∑ i,D i := by
      simpa using hh
    omega

  obtain ⟨x,hx⟩ := ex

  have rest (i : (Fin 25)) (hi : i≠x) :
      8≤D i := by
    by_contra! h
    exact hp ⟨x,i,hi.symm,hx,by omega⟩

  have lower :
      192≤∑ i ∈ univ.erase x,D i := by
    have h := sum_le_sum
      (s := (univ.erase x : Finset (Fin 25)))
      (f := fun _ => (8:ℕ))
      (g := D)
      (fun i hi => rest i (mem_erase.mp hi).1)
    simpa [cardE] using h

  have er := eraseEq x

  have dx : D x≤6 := by
    omega

  by_cases small : D x≤5

  · have ey : ∃ y : (Fin 25),y≠x ∧ D y≤8 := by
      by_contra! h
      have hh := sum_le_sum
        (s := (univ.erase x : Finset (Fin 25)))
        (f := fun _ => (9:ℕ))
        (g := D)
        (fun i hi => by
          have hh := h i (mem_erase.mp hi).1
          omega)
      have hh' :
          216≤∑ i ∈ univ.erase x,D i := by
        simpa [cardE] using hh
      omega

    obtain ⟨y,hy,hy8⟩ := ey

    exact ⟨x,y,hy.symm,by omega⟩

  · have dx6 : D x=6 := by omega

    have others (y : (Fin 25)) (hy : y≠x) :
        D y=8 := by

      have ym : y∈(univ.erase x : Finset (Fin 25)) :=
        mem_erase.mpr ⟨hy,mem_univ y⟩

      have card2 :
          ((univ.erase x).erase y :
            Finset (Fin 25)).card=23 := by
        rw [card_erase_of_mem ym,cardE]

      have h := sum_le_sum
        (s := ((univ.erase x).erase y : Finset (Fin 25)))
        (f := fun _ => (8:ℕ))
        (g := D)
        (fun i hi => rest i
          (mem_erase.mp (mem_erase.mp hi).2).1)

      have lower2 :
          184≤∑ i ∈ (univ.erase x).erase y,D i := by
        simpa [card2] using h

      have e2 := sum_erase_add
        (univ.erase x) D ym

      have lb := rest y hy

      omega

    have ey : ∃ y : (Fin 25),W x y=1 := by

      by_contra hn

      have hz : ∀ i,W x i=0 := by
        intro i
        rcases bits x i with h|h
        · exact (hn ⟨i,h⟩).elim
        · exact h

      have h := row x
      simp [hz] at h
      omega

    obtain ⟨y,hy⟩ := ey

    have ne : x≠y := by
      intro h
      subst y
      have hd := diag x
      omega

    have dy := others y ne.symm

    exact ⟨x,y,ne,by omega⟩

theorem reinsertion_arithmetic
    (core first second : ℕ)
    (hcore : core≤19)
    (budget : first+second≤6) :
    core+first+second≤25 := by
  omega

end OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R3_H2_R1


open SimpleGraph

namespace OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R3_H2_R1

open scoped Classical

lemma erase_total {α : Type*} [DecidableEq α]
    (S : Finset α) {x : α} (hx : x ∈ S)
    (w : α → α → ℕ)
    (sym : ∀ i j, w i j = w j i)
    (diag : w x x = 0) :
    (∑ i ∈ S, ∑ j ∈ S, w i j) =
      (∑ i ∈ S.erase x,
        ∑ j ∈ S.erase x, w i j) +
      2*(∑ j ∈ S.erase x,w x j) := by
  classical
  have outer := sum_erase_add S
    (fun i => ∑ j ∈ S,w i j) hx
  have row (i : α) := sum_erase_add S (w i) hx
  have inner :
      (∑ i ∈ S.erase x, ∑ j ∈ S,w i j) =
      (∑ i ∈ S.erase x,
        ∑ j ∈ S.erase x,w i j) +
      (∑ i ∈ S.erase x,w i x) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl
      (fun i _ => (row i).symm)
  have col :
      (∑ i ∈ S.erase x,w i x) =
        ∑ i ∈ S.erase x,w x i :=
    sum_congr rfl (fun i _ => sym i x)
  rw [inner,col,← row x,diag,add_zero] at outer
  omega

lemma extend_color {α : Type*} [DecidableEq α] (W : Finset α) {x : α} (hx : x∈W)
    (w : α → α → ℕ) (sym : ∀ i j,w i j=w j i) (diag : ∀ i,w i i=0) (c : α → Bool) :
    ∃ f : α → Bool, (∑ i ∈ W, ∑ j ∈ W, if f i=f j then w i j else 0) ≤
      (∑ i ∈ W.erase x,∑ j ∈ W.erase x,if c i=c j then w i j else 0) +
        2*((∑ j ∈ W.erase x,w x j)/2) := by
  classical
  let T := W.erase x
  let count (b : Bool) := ∑ j ∈ T, if b=c j then w x j else 0
  have partition : count false + count true = ∑ j ∈ T,w x j := by
    dsimp [count]; rw [←sum_add_distrib]; apply sum_congr rfl; intro j _; cases c j <;> simp
  have pick : ∃ b : Bool, count b ≤ (∑ j ∈ T,w x j)/2 := by
    by_cases b : count false ≤ count true
    · exact ⟨false,by omega⟩
    · exact ⟨true,by omega⟩
  obtain ⟨b,hb⟩ := pick
  let f i := if i=x then b else c i
  let cost (i j : α) := if f i=f j then w i j else 0
  have sy (i j : α) : cost i j=cost j i := by
    by_cases e : f i=f j
    · simp [cost,e,sym i j]
    · simp [cost,e,Ne.symm e]
  have eq := erase_total W hx cost sy (by simp [cost,diag])
  have agree (i : α) (h : i∈T) : f i=c i := if_neg (mem_erase.mp h).1
  have row : (∑ j ∈ T,cost x j) = count b := by
    apply sum_congr rfl; intro j hj; simp [cost,agree _ hj,f]
  have sub : (∑ i ∈ T,∑ j ∈ T,cost i j) =
      ∑ i ∈ T,∑ j ∈ T,if c i=c j then w i j else 0 := by
    apply sum_congr rfl; intro i hi; apply sum_congr rfl; intro j hj
    simp [cost,agree _ hi,agree _ hj]
  refine ⟨f,?_⟩
  change (∑ i ∈ W,∑ j ∈ W,cost i j) ≤ (∑ i ∈ T,∑ j ∈ T,if c i=c j then w i j else 0)+2*((∑ j ∈ T,w x j)/2)
  change (∑ i ∈ W,∑ j ∈ W,cost i j) = (∑ i ∈ T,∑ j ∈ T,cost i j)+2*(∑ j ∈ T,cost x j) at eq
  rw [eq,sub,row]; omega



theorem weight_sym
    (G : SimpleGraph (Fin 25)) (i j : (Fin 25)) :
    (fun (i j : Fin 25) => if G.Adj i j then (1:ℕ) else 0) i j=(fun (i j : Fin 25) => if G.Adj i j then (1:ℕ) else 0) j i := by
  simp only [G.adj_comm i j]

theorem weight_diag
    (G : SimpleGraph (Fin 25)) (i : (Fin 25)) :
    (fun (i j : Fin 25) => if G.Adj i j then (1:ℕ) else 0) i i=0 := by
  simp

theorem weight_bits
    (G : SimpleGraph (Fin 25)) (i j : (Fin 25)) :
    (fun (i j : Fin 25) => if G.Adj i j then (1:ℕ) else 0) i j=1 ∨ (fun (i j : Fin 25) => if G.Adj i j then (1:ℕ) else 0) i j=0 := by
  by_cases h : G.Adj i j <;> simp [h]

set_option maxHeartbeats 1600000 in
theorem low_density
    (core : (∀ G : SimpleGraph (Fin 25), G.CliqueFree 3 →
    ∀ S : Finset (Fin 25), S.card=23 →
      (¬ ∃ g : (Fin 25) → Fin 5,
        ∀ u v, u∈S → v∈S → G.Adj u v →
          g u+1=g v ∨ g v+1=g u) →
      ∃ b : (Fin 25) → Bool, (fun (S : Finset (Fin 25)) (f : Fin 25 → Bool) => ∑ i ∈ S, ∑ j ∈ S, if f i=f j then (if G.Adj i j then (1:ℕ) else 0) else 0) S b≤38))
    (G : SimpleGraph (Fin 25))
    (tri : G.CliqueFree 3)
    (rigid : (∀ x y : Fin 25, x≠y →
    ¬ ∃ g : Fin 25 → Fin 5,
      ∀ u v, u≠x → u≠y → v≠x → v≠y →
        G.Adj u v → g u+1=g v ∨ g v+1=g u))
    (total : (∑ i,(fun i : Fin 25 => ∑ j : Fin 25, if G.Adj i j then (1:ℕ) else 0) i)≤198) :
    ∃ f : (Fin 25) → Bool,
      (fun (S : Finset (Fin 25)) (f : Fin 25 → Bool) => ∑ i ∈ S, ∑ j ∈ S, if f i=f j then (if G.Adj i j then (1:ℕ) else 0) else 0) univ f≤50 := by

  classical

  obtain ⟨x,y,hxy,budget⟩ :=
    pair_budget ((fun i : Fin 25 => ∑ j : Fin 25, if G.Adj i j then (1:ℕ) else 0)) ((fun (i j : Fin 25) => if G.Adj i j then (1:ℕ) else 0))
      (fun _ => rfl)
      (weight_diag G)
      (weight_bits G)
      total

  let U : Finset (Fin 25) := univ.erase x
  let S : Finset (Fin 25) := U.erase y

  have hyU : y∈U :=
    mem_erase.mpr ⟨hxy.symm,mem_univ y⟩

  have cardU : U.card=24 := by
    simp [U]

  have cardS : S.card=23 := by
    change (U.erase y).card=23
    rw [card_erase_of_mem hyU,cardU]

  have memS (v : (Fin 25))
      (vx : v≠x) (vy : v≠y) : v∈S :=
    mem_erase.mpr
      ⟨vy,mem_erase.mpr ⟨vx,mem_univ v⟩⟩

  have nohom :
      ¬ ∃ g : (Fin 25) → Fin 5,
        ∀ u v, u∈S → v∈S → G.Adj u v →
          g u+1=g v ∨ g v+1=g u := by
    rintro ⟨g,hg⟩
    apply rigid x y hxy
    refine ⟨g,?_⟩
    intro u v ux uy vx vy uv
    exact hg u v (memS u ux uy)
      (memS v vx vy) uv

  obtain ⟨b,hb⟩ :=
    core G tri S cardS nohom

  obtain ⟨c,hc⟩ :=
    extend_color U hyU ((fun (i j : Fin 25) => if G.Adj i j then (1:ℕ) else 0))
      (weight_sym G) (weight_diag G) b

  change (fun (S : Finset (Fin 25)) (f : Fin 25 → Bool) => ∑ i ∈ S, ∑ j ∈ S, if f i=f j then (if G.Adj i j then (1:ℕ) else 0) else 0) U c ≤
    (fun (S : Finset (Fin 25)) (f : Fin 25 → Bool) => ∑ i ∈ S, ∑ j ∈ S, if f i=f j then (if G.Adj i j then (1:ℕ) else 0) else 0) S b +
      2*((∑ j ∈ S,(fun (i j : Fin 25) => if G.Adj i j then (1:ℕ) else 0) y j)/2) at hc

  obtain ⟨f,hf⟩ :=
    extend_color univ (mem_univ x)
      ((fun (i j : Fin 25) => if G.Adj i j then (1:ℕ) else 0)) (weight_sym G)
      (weight_diag G) c

  change (fun (S : Finset (Fin 25)) (f : Fin 25 → Bool) => ∑ i ∈ S, ∑ j ∈ S, if f i=f j then (if G.Adj i j then (1:ℕ) else 0) else 0) univ f ≤
    (fun (S : Finset (Fin 25)) (f : Fin 25 → Bool) => ∑ i ∈ S, ∑ j ∈ S, if f i=f j then (if G.Adj i j then (1:ℕ) else 0) else 0) U c +
      2*((∑ j ∈ U,(fun (i j : Fin 25) => if G.Adj i j then (1:ℕ) else 0) x j)/2) at hf

  have xeq :=
    sum_erase_add (univ : Finset (Fin 25))
      ((fun (i j : Fin 25) => if G.Adj i j then (1:ℕ) else 0) x) (mem_univ x)

  change
    (∑ j ∈ U,(fun (i j : Fin 25) => if G.Adj i j then (1:ℕ) else 0) x j)+(fun (i j : Fin 25) => if G.Adj i j then (1:ℕ) else 0) x x
      = (fun i : Fin 25 => ∑ j : Fin 25, if G.Adj i j then (1:ℕ) else 0) x at xeq

  rw [weight_diag,add_zero] at xeq

  have yeq :=
    sum_erase_add (univ : Finset (Fin 25))
      ((fun (i j : Fin 25) => if G.Adj i j then (1:ℕ) else 0) y) (mem_univ x)

  change
    (∑ j ∈ U,(fun (i j : Fin 25) => if G.Adj i j then (1:ℕ) else 0) y j)+(fun (i j : Fin 25) => if G.Adj i j then (1:ℕ) else 0) y x
      = (fun i : Fin 25 => ∑ j : Fin 25, if G.Adj i j then (1:ℕ) else 0) y at yeq

  rw [weight_sym G y x] at yeq

  have yeq2 :=
    sum_erase_add U ((fun (i j : Fin 25) => if G.Adj i j then (1:ℕ) else 0) y) hyU

  change
    (∑ j ∈ S,(fun (i j : Fin 25) => if G.Adj i j then (1:ℕ) else 0) y j)+(fun (i j : Fin 25) => if G.Adj i j then (1:ℕ) else 0) y y
      = ∑ j ∈ U,(fun (i j : Fin 25) => if G.Adj i j then (1:ℕ) else 0) y j at yeq2

  rw [weight_diag,add_zero] at yeq2

  have dy :
      (∑ j ∈ S,(fun (i j : Fin 25) => if G.Adj i j then (1:ℕ) else 0) y j)
        = (fun i : Fin 25 => ∑ j : Fin 25, if G.Adj i j then (1:ℕ) else 0) y-(fun (i j : Fin 25) => if G.Adj i j then (1:ℕ) else 0) x y := by
    omega

  rw [xeq] at hf
  rw [dy] at hc

  refine ⟨f,?_⟩
  dsimp only at budget hb hc hf xeq yeq yeq2 dy ⊢
  omega

set_option maxHeartbeats 1600000 in
theorem reduction
    (core : (∀ G : SimpleGraph (Fin 25), G.CliqueFree 3 →
    ∀ S : Finset (Fin 25), S.card=23 →
      (¬ ∃ g : (Fin 25) → Fin 5,
        ∀ u v, u∈S → v∈S → G.Adj u v →
          g u+1=g v ∨ g v+1=g u) →
      ∃ b : (Fin 25) → Bool, (fun (S : Finset (Fin 25)) (f : Fin 25 → Bool) => ∑ i ∈ S, ∑ j ∈ S, if f i=f j then (if G.Adj i j then (1:ℕ) else 0) else 0) S b≤38))
    (dense : (∀ G : SimpleGraph (Fin 25), G.CliqueFree 3 →
    198 < (∑ i,(fun i : Fin 25 => ∑ j : Fin 25, if G.Adj i j then (1:ℕ) else 0) i) →
    ∃ b : (Fin 25) → Bool,
      (fun (S : Finset (Fin 25)) (f : Fin 25 → Bool) => ∑ i ∈ S, ∑ j ∈ S, if f i=f j then (if G.Adj i j then (1:ℕ) else 0) else 0) univ b≤50))
    (G : SimpleGraph (Fin 25))
    (tri : G.CliqueFree 3)
    (rigid : (∀ x y : Fin 25, x≠y →
    ¬ ∃ g : Fin 25 → Fin 5,
      ∀ u v, u≠x → u≠y → v≠x → v≠y →
        G.Adj u v → g u+1=g v ∨ g v+1=g u)) :
    ∃ f : (Fin 25) → Bool,
      (∑ i,∑ j,
        if G.Adj i j ∧ f i=f j
        then (1:ℕ) else 0)≤50 := by

  classical

  have ex :
      ∃ f : (Fin 25) → Bool,
        (fun (S : Finset (Fin 25)) (f : Fin 25 → Bool) => ∑ i ∈ S, ∑ j ∈ S, if f i=f j then (if G.Adj i j then (1:ℕ) else 0) else 0) univ f≤50 := by
    by_cases h : (∑ i,(fun i : Fin 25 => ∑ j : Fin 25, if G.Adj i j then (1:ℕ) else 0) i)≤198
    · exact low_density core G tri rigid h
    · exact dense G tri (by omega)

  obtain ⟨f,hf⟩ := ex

  have point (i j : (Fin 25)) :
      (if f i=f j then (fun (i j : Fin 25) => if G.Adj i j then (1:ℕ) else 0) i j else 0)
      = (if G.Adj i j ∧ f i=f j
          then (1:ℕ) else 0) := by
    by_cases h : f i=f j <;> simp [h]

  exact ⟨f,by
    simpa only [point] using hf⟩


def H1 : Prop :=
  ∀ G : SimpleGraph (Fin 25), G.CliqueFree 3 →
    ∀ S : Finset (Fin 25), S.card=23 →
      (¬ ∃ g : (Fin 25) → Fin 5,
        ∀ u v, u∈S → v∈S → G.Adj u v →
          g u+1=g v ∨ g v+1=g u) →
      ∃ b : (Fin 25) → Bool, (fun (S : Finset (Fin 25)) (f : Fin 25 → Bool) => ∑ i ∈ S, ∑ j ∈ S, if f i=f j then (if G.Adj i j then (1:ℕ) else 0) else 0) S b≤38

def H2 : Prop :=
  ∀ G : SimpleGraph (Fin 25), G.CliqueFree 3 →
    198 < (∑ i,(fun i : Fin 25 => ∑ j : Fin 25, if G.Adj i j then (1:ℕ) else 0) i) →
    ∃ b : (Fin 25) → Bool,
      (fun (S : Finset (Fin 25)) (f : Fin 25 → Bool) => ∑ i ∈ S, ∑ j ∈ S, if f i=f j then (if G.Adj i j then (1:ℕ) else 0) else 0) univ b≤50

theorem main : H1 → H2 →
    OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R3.H2 := by
  intro core dense G tri rigid
  exact reduction core dense G tri rigid

end OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R3_H2_R1

