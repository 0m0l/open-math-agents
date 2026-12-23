import OMAStatements.S_mo_472444
import Mathlib

open OMA.S_mo_472444 SimpleGraph

namespace PlaneProof

lemma glue {V : Type} (G : SimpleGraph V) (A B : Set V) (k : ℕ)
    (cover : ∀ v, v ∈ A ∨ v ∈ B)
    (edges : ∀ u v, G.Adj u v → (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B))
    (cl : ∀ u v, u ∈ A ∩ B → v ∈ A ∩ B → u ≠ v → G.Adj u v)
    (ha : Nonempty ((G.induce A).Coloring (Fin k)))
    (hb : Nonempty ((G.induce B).Coloring (Fin k))) :
    Nonempty (G.Coloring (Fin k)) := by
  classical
  obtain ⟨a⟩ := ha
  obtain ⟨b⟩ := hb
  let f : ↥(A ∩ B) → Fin k := fun x => b ⟨x, x.property.2⟩
  let g : ↥(A ∩ B) → Fin k := fun x => a ⟨x, x.property.1⟩
  have hf : Function.Injective f := by
    intro x y h
    by_contra hn
    exact b.valid (v := ⟨x, x.property.2⟩) (w := ⟨y, y.property.2⟩)
      (cl x y x.property y.property (fun e => hn (Subtype.ext e))) h
  have hg : Function.Injective g := by
    intro x y h
    by_contra hn
    exact a.valid (v := ⟨x, x.property.1⟩) (w := ⟨y, y.property.1⟩)
      (cl x y x.property y.property (fun e => hn (Subtype.ext e))) h
  letI := Finite.of_injective f hf
  obtain ⟨σ, hs⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  let c := fun x => if h : x ∈ A then a ⟨x,h⟩ else σ (b ⟨x,(cover x).resolve_left h⟩)
  have cb (x) (hx : x ∈ B) : c x = σ (b ⟨x,hx⟩) := by
    unfold c
    split
    · rename_i h
      exact (hs ⟨x,h,hx⟩).symm
    · rfl
  refine ⟨Coloring.mk c ?_⟩
  intro x y h
  rcases edges x y h with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · simp only [c, dif_pos hx, dif_pos hy]
    exact a.valid h
  · rw [cb x hx, cb y hy]
    exact σ.injective.ne (b.valid h)

lemma critical (n k : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n)
    (hn : ¬ Nonempty (G.Coloring (Fin k)))
    (hc : Nonempty ((G.induce {u | u ≠ v}).Coloring (Fin k))) :
    k ≤ (Finset.univ.filter (fun u => G.Adj v u)).card := by
  obtain ⟨c⟩ := hc
  let S := Finset.univ.filter (fun u => G.Adj v u)
  have adj (x : ↥S) : G.Adj v x := (Finset.mem_filter.mp x.property).2
  let f : ↥S → Fin k := fun x => c ⟨x,(adj x).ne'⟩
  suffices Function.Surjective f by
    simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_surjective f this
  intro i
  by_contra h
  have miss (x) (hx : G.Adj v x) : c ⟨x,hx.ne'⟩ ≠ i :=
    fun e => h ⟨⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩⟩,e⟩
  apply hn
  refine ⟨Coloring.mk (fun x => if h : x = v then i else c ⟨x,h⟩) ?_⟩
  intro x y he
  by_cases hx : x = v
  · subst x
    rw [dif_pos rfl, dif_neg he.ne']
    exact (miss y he).symm
  rw [dif_neg hx]
  by_cases hy : y = v
  · subst y
    rw [dif_pos rfl]
    exact miss x he.symm
  rw [dif_neg hy]
  exact c.valid he

noncomputable def row (p : ℝ × ℝ) : ℤ := ⌊5 * p.2 / 3⌋
noncomputable def col (p : ℝ × ℝ) : ℤ := ⌊5 * p.1 / 4 - 5 * (row p : ℝ) / 2⌋
noncomputable def paint (p : ℝ × ℝ) : Fin 7 :=
  ⟨(col p % 7).toNat, by omega⟩

lemma upper : Nonempty (unitDistGraph.Coloring (Fin 7)) := by
  refine ⟨Coloring.mk paint ?_⟩
  intro p q he eq
  change (p.1 - q.1)^2 + (p.2 - q.2)^2 = 1 at he
  have em : (col p % 7).toNat = (col q % 7).toNat := congrArg Fin.val eq
  let d := row p - row q
  let t := 2 * (col p - col q) + 5 * d
  let x := p.1 - q.1
  let y := p.2 - q.2
  have ry (a) : (row a : ℝ) ≤ 5 * a.2 / 3 ∧ 5 * a.2 / 3 < (row a : ℝ) + 1 :=
    ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  have rx (a) : (col a : ℝ) ≤ 5 * a.1 / 4 - 5 * (row a : ℝ) / 2 ∧
      5 * a.1 / 4 - 5 * (row a : ℝ) / 2 < (col a : ℝ) + 1 :=
    ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  have byy : 3 * (d : ℝ) - 3 < 5*y ∧ 5*y < 3 * (d : ℝ) + 3 := by
    unfold d y
    push_cast
    constructor <;> linarith [ry p, ry q]
  have bxx : 2 * (t : ℝ) - 4 < 5*x ∧ 5*x < 2 * (t : ℝ) + 4 := by
    unfold t d x
    push_cast
    constructor <;> linarith [rx p, rx q]
  change x^2 + y^2 = 1 at he
  have step (a b : ℝ) (h : a^2 + b^2 = 1) : -1 ≤ a ∧ a ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg b]
  have hd : -3 < (d : ℝ) ∧ (d : ℝ) < 3 := by
    constructor <;> linarith [step y x (by linarith)]
  have ht : -5 < (t : ℝ) ∧ (t : ℝ) < 5 := by
    constructor <;> linarith [step x y he]
  norm_cast at hd ht
  have cases' : (d = 0 ∧ t = 0) ∨ (d = 2 ∧ t = -4) ∨ (d = -2 ∧ t = 4) := by
    have ht' : t = 14 * (col p / 7 - col q / 7) + 5*d := by
      unfold t
      omega
    have hz : -1 ≤ col p / 7 - col q / 7 ∧ col p / 7 - col q / 7 ≤ 1 := by omega
    generalize col p / 7 - col q / 7 = z at hz ht'
    rcases hz with ⟨hl,hu⟩
    interval_cases z <;> omega
  rcases cases' with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a] at byy <;> rw [b] at bxx <;>
    norm_num at byy bxx
  · nlinarith [mul_pos (show 0 < 4 - 5*x by linarith) (show 0 < 4 + 5*x by linarith),
      mul_pos (show 0 < 3 - 5*y by linarith) (show 0 < 3 + 5*y by linarith)]
  · nlinarith [sq_nonneg (5*x+4), sq_nonneg (5*y-3)]
  · nlinarith [sq_nonneg (5*x-4), sq_nonneg (5*y+3)]

lemma free : unitDistGraph.CliqueFree 4 := by
  rw [cliqueFree_iff]
  refine ⟨fun f => ?_⟩
  let x (i : Fin 4) := (f i).1 - (f 0).1
  let y (i : Fin 4) := (f i).2 - (f 0).2
  let D (i j) := x i * x j + y i * y j
  have H (i j : Fin 4) (h : i ≠ j) :
      ((f i).1 - (f j).1)^2 + ((f i).2 - (f j).2)^2 = 1 :=
    f.toHom.map_rel' h
  have diag (i) (hi : i ≠ 0) : D i i = 1 := by
    simpa only [D,x,y,pow_two] using H i 0 hi
  have off (i j) (hi : i ≠ 0) (hj : j ≠ 0) (h : i ≠ j) : D i j = 1/2 := by
    unfold D x y
    linarith [H i 0 hi, H j 0 hj, H i j h]
  have det : D 1 1 * D 2 2 * D 3 3 + 2 * D 1 2 * D 1 3 * D 2 3 -
      D 1 1 * D 2 3 ^ 2 - D 2 2 * D 1 3 ^ 2 - D 3 3 * D 1 2 ^ 2 = 0 := by
    unfold D
    ring
  rw [diag 1 (by decide), diag 2 (by decide), diag 3 (by decide),
      off 1 2 (by decide) (by decide) (by decide),
      off 1 3 (by decide) (by decide) (by decide),
      off 2 3 (by decide) (by decide) (by decide)] at det
  norm_num at det

noncomputable def mid (x y s : ℝ) : ℝ × ℝ := ((x + s*y)/2, (y - s*x)/2)

lemma diamond (x y s : ℝ) (h : x^2 + y^2 = 3) (hs : 3*s^2 = 1) :
    unitDistGraph.Adj (0,0) (mid x y s) ∧
    unitDistGraph.Adj (0,0) (mid x y (-s)) ∧
    unitDistGraph.Adj (x,y) (mid x y s) ∧
    unitDistGraph.Adj (x,y) (mid x y (-s)) ∧
    unitDistGraph.Adj (mid x y s) (mid x y (-s)) := by
  simp only [unitDistGraph,mid]
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals first
    | linear_combination (1+s^2)/4 * h + hs/4
    | linear_combination s^2 * h + hs

lemma forced : ∀ a b c d : Fin 3, a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → a = b := by
  decide

lemma lower :
    (∃ f : Fin 3 → ℝ × ℝ, ∀ i j, i ≠ j → unitDistGraph.Adj (f i) (f j)) ∧
    (∃ f : Fin 7 → ℝ × ℝ, ¬ Nonempty ((unitDistGraph.comap f).Coloring (Fin 3))) := by
  let x := Real.sqrt 11 / 2
  let s := Real.sqrt 3 / 3
  have hs : 3*s^2 = 1 := by
    unfold s
    nlinarith [Real.sq_sqrt (show (3:ℝ) ≥ 0 by norm_num)]
  have hx : x^2 = 11/4 := by
    unfold x
    nlinarith [Real.sq_sqrt (show (11:ℝ) ≥ 0 by norm_num)]
  obtain ⟨a,b,c,d,e⟩ := diamond x (1/2) s (by linarith) hs
  obtain ⟨a',b',c',d',e'⟩ := diamond x (-1/2) s (by linarith) hs
  constructor
  · refine ⟨![(0,0),mid x (1/2) s,mid x (1/2) (-s)], ?_⟩
    intro i j h
    fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | exact a | exact b | exact e | exact a.symm | exact b.symm | exact e.symm
  · let f : Fin 7 → ℝ × ℝ := ![(0,0),(x,1/2),(x,-1/2),mid x (1/2) s,
      mid x (1/2) (-s),mid x (-1/2) s,mid x (-1/2) (-s)]
    refine ⟨f, ?_⟩
    rintro ⟨C⟩
    have H (i j : Fin 7) (h : unitDistGraph.Adj (f i) (f j)) : C i ≠ C j := C.valid h
    have u := forced _ _ _ _ (H 0 3 a) (H 0 4 b) (H 1 3 c) (H 1 4 d) (H 3 4 e)
    have v := forced _ _ _ _ (H 0 5 a') (H 0 6 b') (H 2 5 c') (H 2 6 d') (H 5 6 e')
    apply H 1 2 _ (u.symm.trans v)
    change (x-x)^2 + ((1:ℝ)/2 - -1/2)^2 = 1
    ring

lemma pull {n k : ℕ} (f : Fin n → ℝ × ℝ) (C : unitDistGraph.Coloring (Fin k)) :
    Nonempty ((unitDistGraph.comap f).Coloring (Fin k)) :=
  ⟨Coloring.mk (fun i => C (f i)) (fun {_ _} h => C.valid h)⟩

end PlaneProof

open PlaneProof

theorem OMA.solution : type_of% @OMA.S_mo_472444.main := by
  obtain ⟨tri, f, hf⟩ := lower
  obtain ⟨C⟩ := upper
  exact ⟨⟨tri, free⟩, ⟨⟨f,hf⟩, fun ⟨D⟩ => hf (pull f D)⟩,
    ⟨⟨C⟩, fun _ g => pull g C⟩, fun G => glue G, critical⟩
