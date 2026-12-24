import OMAReductions.R_mo_385398_R2
import Mathlib

-- Credit: @a458312
-- Source: https://mathoverflow.net/questions/385398
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/254538

/-!
A ternary filter for alternating path determinants, after the formula in
Left to Solve note 2355268. Expand the determinant by columns, with each
column indexed by a directed edge. A nonzero incidence determinant forces
connectivity. Closing the marked path by one edge, orthogonality balances
each vertex modulo three. Every vertex therefore has degree at least two,
and the degree sum makes this an equality. The edges form one cycle.
Removing the added edge leaves the two permutations in the Leibniz sum.
Finally, pair a colouring with its negative to obtain an integer formula.
-/

namespace VPath
open Finset Matrix Equiv
noncomputable section
open scoped Classical

section
variable {V : Type} [Fintype V] [DecidableEq V]

def freq (p : V → V) (x : V) : ℕ := ∑ i, if p i = x then 1 else 0
lemma freq_total (p : V → V) : ∑ x, freq p x = Fintype.card V := by
  unfold freq
  rw [sum_comm]
  simp
lemma freq_zero (p : V → V) (x : V) : freq p x = 0 ↔ ¬∃ i, p i = x := by
  simp [freq]
lemma freq_mod {p q : V → V}
    (h : ∀ c : V → ZMod 3, ∑ i, c (p i) = ∑ i, c (q i)) (x : V) :
    freq p x % 3 = freq q x % 3 := by
  have e : (freq p x : ZMod 3) = (freq q x : ZMod 3) := by
    simpa [freq] using h (fun y => if y=x then 1 else 0)
  simpa only [ZMod.val_natCast] using congrArg ZMod.val e

/-- Adding an edge from the terminal to the root gives equal numbers of edges and vertices. -/
lemma bij_of_balanced {p q : V → V}
    (hit : ∀ x, (∃ i, p i=x) ∨ ∃ i, q i=x)
    (h : ∀ c : V → ZMod 3, ∑ i, c (p i) = ∑ i, c (q i)) :
    Function.Bijective p ∧ Function.Bijective q := by
  have pos (x : V) : 0 < freq p x + freq q x := by
    rcases hit x with k|k
    · have h₁ : freq p x ≠ 0 := fun h₀ => (freq_zero _ _).mp h₀ k
      omega
    · have h₂ : freq q x ≠ 0 := fun h₀ => (freq_zero _ _).mp h₀ k
      omega
  have lo (x : V) (_ : x∈(univ : Finset V)) : 2 ≤ freq p x + freq q x := by
    have := pos x
    have := freq_mod h x
    omega
  have eq (x : V) : freq p x + freq q x = 2 := by
    by_contra bad
    have lt := sum_lt_sum lo ⟨x,mem_univ _,lt_of_le_of_ne (lo x (mem_univ _)) (Ne.symm bad)⟩
    rw [sum_add_distrib, freq_total, freq_total, sum_const,card_univ,smul_eq_mul] at lt
    omega
  have both (x : V) : freq p x ≠ 0 ∧ freq q x ≠ 0 := by
    have := eq x
    have := freq_mod h x
    omega
  constructor <;> refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_,rfl⟩ <;> intro x
  · exact not_not.mp (mt (freq_zero p x).mpr (both x).1)
  · exact not_not.mp (mt (freq_zero q x).mpr (both x).2)
end

section
abbrev Edge (V : Type) := Option V × Option V
variable {V : Type} [Fintype V]
def val {R : Type} [Zero R] (x : V → R) (u : Option V) := u.elim 0 x
def energy {R : Type} [AddCommGroup R] (x : V → R) (a : Edge V) := val x a.2 - val x a.1
def Balanced (p : V → Edge V) (q : V) :=
  ∀ c : V → ZMod 3, ∑ k, energy c (p k) = c q

def tails (p : V → Edge V) (q : V) (k : Option V) := k.elim (some q) (fun i => (p i).1)
def heads (p : V → Edge V) (k : Option V) := k.elim none (fun i => (p i).2)

lemma close_cycle {p : V → Edge V} {q : V} (h : Balanced p q) (c : Option V → ZMod 3) :
    ∑ i, c (heads p i) = ∑ i, c (tails p q i) := by
  let w (i : V) := c (some i) - c none
  have e (u : Option V) : val w u = c u - c none := by cases u <;> simp [val,w]
  specialize h w
  simp only [energy,e,sub_sub_sub_cancel_right,sum_sub_distrib,w] at h
  rw [Fintype.sum_option,Fintype.sum_option]
  simp only [heads,tails,Option.elim_none,Option.elim_some]
  linear_combination h

variable [DecidableEq V]
def coeff (i : V) (a : Edge V) : ℂ :=
  (if a.2=some i then 1 else 0) - (if a.1=some i then 1 else 0)
def inc (p : V → Edge V) : Matrix V V ℂ := Matrix.of fun i k => coeff i (p k)

lemma eval_vec (x : V → ℂ) (p : V → Edge V) (k : V) :
    (x ᵥ* inc p) k = energy x (p k) := by
  have e (u : Option V) : (∑ i, x i * (if u=some i then (1:ℂ) else 0)) = val x u := by
    cases u <;> simp [val]
  simp only [vecMul,dotProduct,inc,of_apply,coeff,mul_sub,sum_sub_distrib,e,energy]


/-- An edge-invariant labelling is constant when the reduced incidence matrix is nonsingular. -/
lemma connected {p : V → Edge V} (hp : (inc p).det ≠ 0) (f : Option V → ℂ)
    (hf : ∀ i, f (p i).1 = f (p i).2) : ∀ x, f x = f none := by
  let u (i : V) := f (some i)-f none
  have e (x : Option V) : val u x = f x - f none := by cases x <;> simp [val,u]
  have z : u ᵥ* inc p = 0 ᵥ* inc p := by
    ext k
    rw [eval_vec,zero_vecMul]
    simp [energy,e,hf]
  have h := vecMul_injective_of_isUnit ((inc p).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hp)) z
  intro x
  cases x with
  | none => rfl
  | some i => exact sub_eq_zero.mp (congrFun h i)

lemma cover {p : V → Edge V} (hp : (inc p).det ≠ 0) (q : V) (x : Option V) :
    (∃ i, heads p i=x) ∨ ∃ i, tails p q i=x := by
  by_contra! h
  have hx := h.1 none
  let f (z : Option V) : ℂ := if z=x then 1 else 0
  have hf (i : V) : f (p i).1=f (p i).2 := by
    have a : (p i).1≠x := h.2 (some i)
    have b : (p i).2≠x := h.1 (some i)
    simp [f,a,b]
  have := connected hp f hf x
  change none≠x at hx
  simp [f,hx] at this
end

section
variable {α : Type} [Fintype α]
def OneOrbit (p : Perm α) (a : α) : Prop :=
  ∀ f : α → ℂ, (∀ z, f z=f (p z)) → ∀ z, f z=f a

/-- A return before the cardinality would leave a proper invariant subset. -/
lemma no_return {p : Perm α} {a : α} (trans : OneOrbit p a) {d : ℕ} (hd : 0<d)
    (same : (p : α → α)^[d] a = a) : Fintype.card α ≤ d := by
  let g (i : ℕ) := (p : α → α)^[i] a
  have next (i : ℕ) : g (i+1) = p (g i) := Function.iterate_succ_apply' _ _ _
  let f (z : α) : ℂ := if ∃ i < d, g i = z then 1 else 0
  have step (z : α) : (∃ i < d, g i = z) ↔ (∃ i < d, g i = p z) := by
    constructor
    · rintro ⟨i,hi,rfl⟩
      by_cases last : i+1=d
      · exact ⟨0,hd, show a = p (g i) from (same.symm.trans (by rw [← last];exact next i))⟩
      exact ⟨i+1,by omega,next _⟩
    · rintro ⟨i,hi,e⟩
      cases i with
      | zero =>
        refine ⟨d-1,by omega,p.injective ?_⟩
        rw [← next, Nat.sub_add_cancel hd]
        exact same.trans e
      | succ i =>
        rw [next] at e
        exact ⟨i,by omega,p.injective e⟩
  have stay (z) : f z = f (p z) := by simp only [f,← step z]
  have onto : Function.Surjective (fun i : Fin d => g i.val) := by
    intro z
    have e := trans f stay z
    have e0 : ∃ i < d, g i = a := ⟨0,hd,rfl⟩
    unfold f at e
    rw [if_pos e0] at e
    split at e
    next h =>
      obtain ⟨i,hi,u⟩ := h
      exact ⟨⟨i,hi⟩,u⟩
    next => norm_num at e
  simpa using Fintype.card_le_of_surjective _ onto

lemma orbit_distinct {p : Perm α} {a : α} (trans : OneOrbit p a) {i j : ℕ}
    (hi : i < Fintype.card α) (hj : j < Fintype.card α)
    (eq : (p : α → α)^[i] a = (p : α → α)^[j] a) : i=j := by
  have lt (u v : ℕ) (h : u < v) (up : v < Fintype.card α)
      (e : (p : α → α)^[u] a = (p : α → α)^[v] a) : False := by
    have r : (p : α → α)^[v-u] a = a := by
      apply p.injective.iterate u
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le h.le]
      exact e.symm
    have := no_return trans (show 0<v-u by omega) r
    omega
  rcases lt_trichotomy i j with u|u|u
  · exact (lt _ _ u hj eq).elim
  · exact u
  · exact (lt _ _ u hi eq.symm).elim
end

section

/-- Both endpoint maps are permutations, giving a successor permutation on the augmented vertex set. -/
lemma circuit {V : Type} [Fintype V] [DecidableEq V] {p : V → Edge V} {q : V}
    (reg : (inc p).det ≠ 0) (bal : Balanced p q) :
    ∃ (π : Perm (Option V)) (θ : Perm V), OneOrbit π none ∧
       π (some q) = none ∧ ∀ i, (p i).2 = some (θ i) ∧ π (p i).1 = (p i).2 := by
  obtain ⟨hb,ha⟩ := bij_of_balanced (cover reg q) (close_cycle bal)
  let a := Equiv.ofBijective _ ha
  let b := Equiv.ofBijective _ hb
  let π := a.symm.trans b
  have act (k) : π (tails p q k) = heads p k := by
    change b (a.symm (a k)) = b k
    rw [symm_apply_apply]
  have present (i) : ∃ v, (p i).2 = some v := by
    cases e : (p i).2 with
    | none =>
      have h := hb.1 (show heads p (some i)=heads p none from e)
      contradiction
    | some v => exact ⟨v,rfl⟩
  choose t ht using present
  have ti : Function.Injective t := by
    intro i j e
    exact Option.some.inj (hb.1 (show heads p (some i)=heads p (some j)
      from (ht i).trans ((congrArg some e).trans (ht j).symm)))
  let θ := Equiv.ofBijective t ((Fintype.bijective_iff_injective_and_card _).mpr ⟨ti,rfl⟩)
  refine ⟨π,θ,?_,act none, fun i => ⟨ht i,act (some i)⟩⟩
  intro f hf
  apply connected reg f
  intro i
  exact (hf (p i).1).trans (congrArg f (act (some i)))

variable {n : ℕ}
abbrev N (n : ℕ) := Fin (n+1)
def prev (σ : Perm (N n)) (k : N n) : Option (N n) :=
  if h : k.val=0 then none else some (σ ⟨k.val-1,by omega⟩)

def arcs (σ τ : Perm (N n)) (k : N n) : Edge (N n) :=
  (prev σ (τ k),some (σ (τ k)))
def encode (z : Perm (N n) × Perm (N n)) :=
  (arcs z.1 z.2,z.1 (Fin.last n))

lemma order_cycle {π : Perm (Option (N n))} (h : OneOrbit π none) :
    ∃ σ : Perm (N n), ∀ k, π (prev σ k) = some (σ k) := by
  let v (k : ℕ) := (π : Option (N n) → Option (N n))^[k] none
  have sz : Fintype.card (Option (N n)) = n+2 := by simp [N]
  have oks (k : N n) : ∃ x, v (k.val+1) = some x := by
    cases e : v (k.val+1) with
    | some x => exact ⟨x,rfl⟩
    | none =>
      have := orbit_distinct h (i:=k.val+1) (j:=0) (by omega) (by omega) e
      omega
  choose a ha using oks
  have inj : Function.Injective a := by
    intro i j e
    have eq := (ha i).trans ((congrArg some e).trans (ha j).symm)
    have := orbit_distinct h (i:=i.val+1) (j:=j.val+1) (by omega) (by omega) eq
    exact Fin.ext (by omega)
  let σ := Equiv.ofBijective a ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,rfl⟩)
  refine ⟨σ,fun k => ?_⟩
  have before : prev σ k = v k.val := by
    unfold prev
    split
    next e => rw [e]; rfl
    next e =>
      let i : N n := ⟨k.val-1,by omega⟩
      have q := ha i
      rw [show i.val+1=k.val by unfold i; simp;omega] at q
      exact q.symm
  rw [before,← show v (k.val+1)=some (σ k) from ha k]
  exact (Function.iterate_succ_apply' _ _ _).symm
end

section
variable {n : ℕ}

/-- Each surviving edge list is a Hamiltonian path with its edges in some column order. -/
theorem survive {p : N n → Edge (N n)} {q : N n}
    (reg : (inc p).det ≠ 0) (bal : Balanced p q) :
    ∃ z, encode z = (p,q) := by
  obtain ⟨π,θ,ho,hq,hw⟩ := circuit reg bal
  obtain ⟨σ,hs⟩ := order_cycle ho
  let τ := θ.trans σ.symm
  have he (k) : σ (τ k) = θ k := σ.apply_symm_apply _
  refine ⟨(σ,τ),?_⟩
  apply Prod.ext
  · change arcs σ τ=p
    funext k
    have e : some (σ (τ k)) = (p k).2 := by rw [he];exact (hw k).1.symm
    exact Prod.ext (π.injective ((hs (τ k)).trans (e.trans (hw k).2.symm))) e
  · change σ (Fin.last n)=q
    obtain ⟨i,rfl⟩ := σ.surjective q
    suffices h : i=Fin.last n by rw [h]
    by_contra ne
    have lo : i.val<n := by
      have : i.val ≠ n := fun e => ne (Fin.ext e)
      omega
    let j : N n := ⟨i.val+1,by omega⟩
    have e : prev σ j = some (σ i) := by simp [prev,j]
    have := hs j
    rw [e,hq] at this
    contradiction

lemma prev_injective (σ : Perm (N n)) : Function.Injective (prev σ) := by
  intro i j h
  unfold prev at h
  by_cases a : i.val=0 <;> by_cases b : j.val=0
  · exact Fin.ext (by omega)
  · simp [a,b] at h
  · simp [a,b] at h
  · rw [dif_neg a,dif_neg b] at h
    have := congrArg Fin.val (σ.injective (Option.some.inj h))
    exact Fin.ext (by simp at this;omega)


/-- Recover the first edge at the root and follow its successors. -/
theorem encode_injective : Function.Injective (encode (n:=n)) := by
  rintro ⟨σ,τ⟩ ⟨ρ,υ⟩ eq
  have h : arcs σ τ = arcs ρ υ := congrArg Prod.fst eq
  have path (i : N n) : ∃ j, prev σ i=prev ρ j ∧ σ i=ρ j := by
    refine ⟨υ (τ.symm i),?_⟩
    have z := congrFun h (τ.symm i)
    simp only [arcs,apply_symm_apply,Prod.mk.injEq,Option.some.injEq] at z
    exact z
  have same : σ=ρ := by
    ext i
    suffices hh : ∀ k : ℕ, ∀ j : N n, j.val=k → σ j=ρ j from
      congrArg Fin.val (hh _ i rfl)
    intro k
    induction k with
    | zero =>
      intro j e
      obtain ⟨u,hu,he⟩ := path j
      have q : prev ρ j=prev ρ u := by rw [← hu];simp [prev,e]
      rwa [← prev_injective ρ q] at he
    | succ k ih =>
      intro j e
      obtain ⟨u,hu,he⟩ := path j
      have q : prev ρ j=prev ρ u := by
        rw [← hu]
        simp only [prev, dif_neg (show j.val ≠ 0 by omega)]
        rw [ih ⟨j.val-1,by omega⟩ (by simp [e])]
      rwa [← prev_injective ρ q] at he
  subst ρ
  suffices hh : τ=υ by rw [hh]
  apply Equiv.ext
  intro k
  exact σ.injective (Option.some.inj (congrArg Prod.snd (congrFun h k)))
end

section
variable {n : ℕ}
lemma arcs_balanced (σ τ : Perm (N n)) : Balanced (arcs σ τ) (σ (Fin.last n)) := by
  intro c
  have t := Equiv.sum_comp τ (fun j => c (σ j) - val c (prev σ j))
  simp only [arcs,energy,val,Option.elim_some]
  change ∑ k, (c (σ (τ k))-val c (prev σ (τ k))) = _
  rw [t,sum_sub_distrib,Fin.sum_univ_castSucc (fun i => c (σ i)),
    Fin.sum_univ_succ (fun i => val c (prev σ i))]
  simp [val,prev]
  exact add_sub_cancel_left _ _

def stair (n : ℕ) : Matrix (N n) (N n) ℂ :=
  Matrix.of fun i j => (if j=i then 1 else 0) - (if i.val+1=j.val then 1 else 0)
lemma stair_det (n : ℕ) : (stair n).det = 1 := by
  have h : (stair n).IsUpperTriangular := by
    intro i j h
    change j < i at h
    have l : j.val < i.val := h
    simp [stair, ne_of_lt h,show i.val+1≠j.val by omega]
  rw [Matrix.det_of_isUpperTriangular h]
  simp [stair]
lemma coeff_arc (σ : Perm (N n)) (i j : N n) :
    coeff i (prev σ j,some (σ j)) = stair n (σ.symm i) j := by
  have e : σ j=i ↔ j=σ.symm i := by rw [← σ.eq_symm_apply]
  have z : prev σ j=some i ↔ (σ.symm i).val+1=j.val := by
    unfold prev
    split
    next h => simp [h]
    next h =>
      rw [Option.some.injEq, ← σ.eq_symm_apply, Fin.ext_iff]
      simp only
      omega
  simp only [coeff,stair,of_apply,Option.some.injEq,e,z]

def signC {α : Type} [DecidableEq α] [Fintype α] (σ : Perm α) : ℂ :=
  ((Equiv.Perm.sign σ : ℤ) : ℂ)

/-- In path order the incidence matrix is upper triangular with unit diagonal. -/
lemma arcs_det (σ τ : Perm (N n)) : (inc (arcs σ τ)).det = signC σ * signC τ := by
  have h : inc (arcs σ τ) = ((stair n).submatrix id τ).submatrix σ.symm id := by
    ext i j
    exact coeff_arc σ i (τ j)
  rw [h,Matrix.det_permute,Matrix.det_permute',stair_det]
  simp [signC]
end

section
abbrev Colour := ZMod 3
def ω : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I / ↑(3:ℕ))
lemma primitive : IsPrimitiveRoot ω 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
def phase (x : Colour) : ℂ := ω^x.val
lemma phase_zero : phase 0 = 1 := by simp [phase]
lemma phase_eq (x : Colour) : phase x=1 ↔ x=0 := by
  rw [phase, primitive.pow_eq_one_iff_dvd]
  decide +revert
lemma phase_add (x y : Colour) : phase (x+y) = phase x * phase y := by
  unfold phase
  rw [ZMod.val_add,← pow_add]
  set m := x.val+y.val
  conv_rhs => rw [← Nat.mod_add_div m 3,pow_add,pow_mul,primitive.pow_eq_one,one_pow,mul_one]
lemma phase_prod {I : Type} (s : Finset I) (x : I → Colour) :
    (∏ i ∈ s, phase (x i)) = phase (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [phase_zero]
  | @insert i s h ih => rw [prod_insert h,sum_insert h,phase_add,ih]

def skew (d : Colour) : ℤ := if d=0 then 0 else if d=1 then 1 else -1
def symmW (d : Colour) : ℤ := if d=0 then 2 else -1
def scale : ℂ := ω-ω^2
lemma cube_id : ω^2+ω = -1 := by
  have ne : ω-1≠0 := sub_ne_zero.mpr (primitive.ne_one (by decide))
  apply mul_left_cancel₀ ne
  linear_combination primitive.pow_eq_one
lemma scale_sq : scale^2 = -3 := by
  unfold scale
  rw [show ω^2= -1-ω by linear_combination cube_id]
  linear_combination 4*cube_id

lemma color_cases (x : Colour) : x=0 ∨ x=1 ∨ x= -1 := by decide +revert
lemma phase_minus (x : Colour) : phase x - phase (-x) = scale * (skew x : ℂ) := by
  have z : phase 1=ω := by rw [phase,show (1:Colour).val=1 by decide,pow_one]
  have w : phase (-1)=ω^2 := by rw [phase,show (-1:Colour).val=2 by decide]
  rcases color_cases x with rfl|rfl|rfl <;>
    simp [skew,scale,z,w,show (-1:Colour)≠1 by decide]
lemma phase_plus (x : Colour) : phase x + phase (-x) = (symmW x : ℂ) := by
  have z : phase 1=ω := by rw [phase,show (1:Colour).val=1 by decide,pow_one]
  have w : phase (-1)=ω^2 := by rw [phase,show (-1:Colour).val=2 by decide]
  rcases color_cases x with rfl|rfl|rfl <;>
    norm_num [symmW,z,w,phase_zero] <;> linear_combination cube_id
end

section
variable {V : Type} [Fintype V]
def residue (c : V → Colour) (p : V → Edge V) (q : V) : Colour :=
  (∑ k, energy c (p k)) - c q
lemma residue_add (c d : V → Colour) (p : V → Edge V) (q : V) :
    residue (c+d) p q = residue c p q + residue d p q := by
  have e (u : Option V) : val (c+d) u = val c u + val d u := by cases u <;> simp [val]
  have g (k : V) : energy (c+d) (p k) = energy c (p k)+energy d (p k) := by
    simp only [energy,e]
    abel
  simp only [residue,Pi.add_apply,g,sum_add_distrib]
  abel

variable [DecidableEq V]

/-- Translating by any colouring with nonzero residue annihilates the sum. -/
theorem orthogonal (p : V → Edge V) (q : V) :
    ∑ c : V → Colour, phase (residue c p q) =
      if Balanced p q then (3:ℂ)^Fintype.card V else 0 := by
  split
  next b =>
    have zero (c : V → Colour) : residue c p q = 0 := sub_eq_zero.mpr (b c)
    simp [zero,phase_zero,Colour,ZMod.card]
  next bad =>
    unfold Balanced at bad
    push Not at bad
    obtain ⟨d,hd⟩ := bad
    have ne : phase (residue d p q) ≠ 1 :=
      mt (phase_eq _).mp (sub_ne_zero.mpr hd)
    have e := Equiv.sum_comp (Equiv.addLeft d) (fun c => phase (residue c p q))
    simp only [Equiv.coe_addLeft,residue_add,phase_add,← Finset.mul_sum] at e
    exact (mul_eq_zero.mp (show (phase (residue d p q)-1) *
      (∑ c : V → Colour, phase (residue c p q)) = 0 by rw [sub_mul,one_mul,e,sub_self])).resolve_left
      (sub_ne_zero.mpr ne)
end

section
variable {V : Type} [Fintype V] [DecidableEq V]
def mix (h : V → Edge V → ℂ) : Matrix V V ℂ :=
  Matrix.of fun i k => ∑ a, coeff i a * h k a


/-- Column multilinearity with one directed edge per column. -/
lemma expand (h : V → Edge V → ℂ) :
    (mix h).det = ∑ p : V → Edge V, (inc p).det * ∏ k, h k (p k) := by
  rw [Matrix.det_apply']
  simp only [mix,of_apply]
  have f (σ : Perm V) :
      ∏ k, ∑ a, coeff (σ k) a * h k a =
      ∑ p : V → Edge V, (∏ k, coeff (σ k) (p k)) * ∏ k, h k (p k) := by
    rw [Fintype.prod_sum]
    simp_rw [prod_mul_distrib]
  simp_rw [f,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [Matrix.det_apply',Finset.sum_mul]
  simp only [inc,of_apply,mul_assoc]
end

section
variable {V : Type} [Fintype V] [DecidableEq V]
def colored (h : V → Edge V → ℂ) (c : V → Colour) :=
  mix (fun k a => phase (energy c a) * h k a)
def weight (c : V → Colour) : ℂ := ∑ q, phase (-c q)

def contribution (h : V → Edge V → ℂ) (y : (V → Edge V) × V) : ℂ :=
  if Balanced y.1 y.2 then (inc y.1).det * ∏ k, h k (y.1 k) else 0

lemma expand_colored (h : V → Edge V → ℂ) (c : V → Colour) :
    weight c * (colored h c).det =
    ∑ y : (V → Edge V) × V, phase (residue c y.1 y.2) *
      ((inc y.1).det * ∏ k, h k (y.1 k)) := by
  rw [colored,expand,Fintype.sum_prod_type,Finset.mul_sum]
  apply sum_congr rfl
  intro p _
  rw [weight,Finset.sum_mul]
  apply sum_congr rfl
  intro q _
  simp only [residue,sub_eq_add_neg,phase_add,prod_mul_distrib]
  rw [phase_prod]
  ring

theorem weighted (h : V → Edge V → ℂ) :
    ∑ c, weight c * (colored h c).det =
    (3:ℂ)^Fintype.card V * ∑ y : (V → Edge V) × V, contribution h y := by
  simp_rw [expand_colored]
  rw [sum_comm,Finset.mul_sum]
  apply sum_congr rfl
  intro y _
  rw [← Finset.sum_mul,orthogonal y.1 y.2]
  unfold contribution
  split <;> simp
end

section
variable {n : ℕ}

def matrixOfPath (h : N n → Edge (N n) → ℂ) (σ : Perm (N n)) : Matrix (N n) (N n) ℂ :=
  Matrix.of fun i k => h k (prev σ i,some (σ i))

lemma fill (h : N n → Edge (N n) → ℂ) :
    ∑ y, contribution h y = ∑ z : Perm (N n) × Perm (N n), contribution h (encode z) := by
  symm
  apply Fintype.sum_of_injective encode encode_injective
  · rintro ⟨p,q⟩ out
    by_cases b : Balanced p q
    · have h0 : (inc p).det=0 := by
        by_contra reg
        exact out (survive reg b)
      simp [contribution,h0]
    · simp [contribution,b]
  · intro; rfl


/-- The character identity also works for arbitrary complex weights on ordered edges. -/
theorem path_formula (h : N n → Edge (N n) → ℂ) :
    ∑ c, weight c * (colored h c).det =
    (3:ℂ)^(n+1) * ∑ σ, signC σ * (matrixOfPath h σ).det := by
  rw [weighted,fill,Fintype.sum_prod_type,show Fintype.card (N n)=n+1 from Fintype.card_fin _]
  congr 1
  apply sum_congr rfl
  intro σ _
  rw [Matrix.det_apply',Finset.mul_sum]
  apply sum_congr rfl
  intro τ _
  simp only [contribution,encode,if_pos (arcs_balanced σ τ),arcs_det,arcs,
    matrixOfPath,of_apply,signC,mul_assoc]
end

section
variable {V : Type} [Fintype V] [DecidableEq V]
lemma mix_entry (h : V → Edge V → ℂ) (i k : V) :
    mix h i k = ∑ u, (h k (u,some i) - h k (some i,u)) := by
  simp only [mix,of_apply,Fintype.sum_prod_type,coeff,sub_mul,sum_sub_distrib]
  simp [ite_mul]

def flipVal (r : Bool) (x : Colour) : Colour := if r then -x else x
def factor (r : Bool) : ℂ := if r then -scale else scale
def colScale (r : Bool) (k : ℕ) : ℂ := if Even k then factor r else 1
def part (d : Colour) (k : ℕ) : ℤ := if Even k then skew d else symmW d

lemma eval_pair (r : Bool) (x : ℂ) (d : Colour) (k : ℕ) :
    phase (flipVal r d)*x^k-phase (-(flipVal r d))*(-x)^k =
      colScale r k * ((part d k : ℂ)*x^k) := by
  by_cases even : Even k
  · rw [even.neg_pow,← sub_mul]
    cases r
    · simp [part,colScale,even,factor,flipVal,phase_minus,mul_assoc]
    · simp only [part,colScale,even,if_true,factor,flipVal,neg_neg]
      linear_combination -(x^k) * phase_minus d
  · have odd := Nat.not_even_iff_odd.mp even
    rw [odd.neg_pow,mul_neg,sub_neg_eq_add,← add_mul]
    simp only [part,colScale,if_neg even,one_mul]
    cases r
    · exact congrArg (· * x^k) (phase_plus d)
    · simp only [flipVal,if_true,neg_neg]
      rw [add_comm,phase_plus]

variable {n : ℕ}
def powers (x : N n → ℤ) (k : N n) (e : Edge (N n)) := ((energy x e : ℤ) : ℂ)^k.val
def integral (x : N n → ℤ) (c : N n → Colour) : Matrix (N n) (N n) ℤ :=
  Matrix.of fun i k =>
    ∑ u : Option (N n), part (c i - val c u) k.val * (x i - val x u)^k.val

lemma colored_entry (x : N n → ℤ) (c : N n → Colour) (r : Bool) (i k : N n) :
    colored (powers x) (flipVal r ∘ c) i k = colScale r k.val * (integral x c i k : ℂ) := by
  rw [colored,mix_entry,integral,of_apply,Int.cast_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro u _
  have f : energy (flipVal r ∘ c) (u,some i) = flipVal r (c i - val c u) := by
    cases u <;> cases r <;> simp [energy,flipVal,val]; abel
  have g : energy (flipVal r ∘ c) (some i,u) = -flipVal r (c i - val c u) := by
    rw [← f]
    simp only [energy,neg_sub]
  have z : energy x (some i,u) = -(x i - val x u) := by simp [energy,val]
  have t : energy x (u,some i) = x i - val x u := rfl
  simp only [f,g,powers,z,t,Int.cast_neg,Int.cast_mul,Int.cast_pow]
  exact eval_pair _ _ _ _
end

section
lemma scale_prod (r : Bool) (m : ℕ) :
    ∏ k : Fin m, colScale r k.val = factor r ^ ((m+1)/2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    rw [ih,colScale]
    by_cases h : Even m
    · obtain ⟨j,rfl⟩ := h
      rw [if_pos (show Even (j+j) from ⟨j,rfl⟩),
        show (j+j+1+1)/2=(j+j+1)/2+1 by omega,pow_succ]
    · have h' := Nat.not_even_iff_odd.mp h
      obtain ⟨j,rfl⟩ := h'
      rw [if_neg h,mul_one]
      congr 1; omega
variable {n : ℕ}

/-- The even columns carry a common factor whose square is minus three. -/
lemma colored_det (x : N n → ℤ) (c : N n → Colour) (r : Bool) :
    (colored (powers x) (flipVal r ∘ c)).det =
    factor r ^ ((n+2)/2) * ((integral x c).det : ℂ) := by
  let d : N n → ℂ := fun k => colScale r k.val
  have h : colored (powers x) (flipVal r ∘ c) =
      (integral x c).map (fun v => (v:ℂ)) * diagonal d := by
    ext i k
    rw [colored_entry,mul_diagonal,map_apply]
    exact mul_comm _ _
  rw [h,det_mul,det_diagonal,Int.cast_det,mul_comm,show ∏ k, d k = factor r^((n+2)/2) from
    scale_prod r (n+1)]

def pref (m : ℕ) : ℂ := (-3:ℂ)^(m/2) * if Even m then 1 else 3
def winding (m : ℕ) (u : Colour) : ℤ := if Even m then symmW u else skew u
lemma paired_phase (u : Colour) (m : ℕ) :
    phase (-u)*factor false^m+phase u*factor true^m=pref m*(winding m u : ℂ) := by
  have f : factor false=scale := rfl
  have t : factor true= -scale := rfl
  rw [f,t]
  by_cases h : Even m
  · have hs : scale^m = (-3:ℂ)^(m/2) := by
      obtain ⟨k,rfl⟩ := h
      rw [show (k+k)/2=k by omega,← scale_sq,← pow_mul,two_mul]
    rw [h.neg_pow,hs,pref,winding,if_pos h,if_pos h,← phase_plus]
    ring
  · have ho := Nat.not_even_iff_odd.mp h
    have hs : scale^m = (-3:ℂ)^(m/2)*scale := by
      obtain ⟨k,rfl⟩ := ho
      rw [show (2*k+1)/2=k by omega,pow_succ,pow_mul,scale_sq]
    rw [ho.neg_pow,hs,pref,winding,if_neg h,if_neg h]
    calc
      _ = -(phase u-phase (-u))*((-3:ℂ)^(m/2)*scale) := by ring
      _ = -scale^2*((-3:ℂ)^(m/2))*(skew u : ℂ) := by rw [phase_minus];ring
      _ = _ := by rw [scale_sq];ring
end

section
variable {n : ℕ}
def intWeight (m : ℕ) (c : N n → Colour) := ∑ i, winding m (c i)
lemma paired_weight (c : N n → Colour) (m : ℕ) :
    weight c * factor false ^ m + weight (-c) * factor true ^ m =
      pref m * (intWeight m c : ℂ) := by
  simp only [weight,intWeight,Pi.neg_apply,neg_neg,Int.cast_sum,
    Finset.sum_mul,Finset.mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => paired_phase (c i) m

def W (x : N n → ℤ) (c : N n → Colour) := weight c * (colored (powers x) c).det
lemma paired_det (x : N n → ℤ) (c : N n → Colour) :
    W x c + W x (-c) =
    pref ((n+2)/2) * (((intWeight ((n+2)/2) c * (integral x c).det : ℤ)) : ℂ) := by
  have a : flipVal false ∘ c = c := rfl
  have b : flipVal true ∘ c = -c := rfl
  have p := colored_det x c false
  have q := colored_det x c true
  rw [a] at p
  rw [b] at q
  rw [W,W,p,q,← mul_assoc,← mul_assoc (weight (-c)),← add_mul,paired_weight,
    Int.cast_mul,mul_assoc]


/-- Pair opposite colourings before summing the integer determinants. -/
theorem combine (x : N n → ℤ) :
    2 * ∑ c, W x c =
    pref ((n+2)/2) * (((∑ c, intWeight ((n+2)/2) c * (integral x c).det) : ℤ) : ℂ) := by
  have neg := Equiv.sum_comp (Equiv.neg (N n → Colour)) (W x)
  rw [two_mul]
  conv_lhs => rhs; rw [← neg]
  rw [← sum_add_distrib,Int.cast_sum,Finset.mul_sum]
  exact sum_congr rfl fun c _ => paired_det x c
end

section
open OMA.S_mo_385398
variable {n : ℕ}
def evaluate (x : N n → ℤ) := MvPolynomial.eval₂Hom (algebraMap ℚ ℂ) (fun i => (x i : ℂ))
lemma entry_eval (x : N n → ℤ) (σ : Perm (N n)) (k : N n) :
    evaluate x (diffs (n+1) σ k) =
    ((energy x (prev σ k,some (σ k)) : ℤ) : ℂ) := by
  by_cases hk : k.val=0 <;> simp [evaluate,OMA.S_mo_385398.diffs,prev,energy,val,hk]

lemma eval_path (x : N n → ℤ) (σ : Perm (N n)) :
    evaluate x (Matrix.vandermonde (diffs (n+1) σ)).det =
    (matrixOfPath (powers x) σ).det := by
  rw [RingHom.map_det]
  congr 1
  ext i k
  change evaluate x (Matrix.vandermonde (diffs (n+1) σ) i k) = _
  rw [Matrix.vandermonde_apply,map_pow,entry_eval]
  rfl

theorem weighted_D (x : N n → ℤ) :
    ∑ c, weight c * (colored (powers x) c).det =
      (3:ℂ)^(n+1) * evaluate x (D (n+1)) := by
  rw [path_formula,D,map_sum]
  congr 1
  apply sum_congr rfl
  intro σ _
  rw [map_mul,map_intCast,eval_path]
  rfl
end

theorem prove_all : OMA.R_mo_385398_R2.H1 := by
  intro n x
  have e := combine (n:=n) x
  unfold W at e
  rw [weighted_D,← mul_assoc] at e
  exact e

end
end VPath

theorem OMA.solution : OMA.R_mo_385398_R2.H1 := VPath.prove_all
