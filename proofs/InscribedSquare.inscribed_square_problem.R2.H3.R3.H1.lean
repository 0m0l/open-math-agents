import OMAReductions.R_InscribedSquare_inscribed_square_problem_R2_H3_R3

/-!
A parity proof of the grid contour lemma. A two-sheeted graph records the parity
of crossings of the ray. If no path exchanges the sheets, we get a potential.
Summing its differences around the cells cancels all internal sides, leaving
one unit of flux at the origin. A shortest sheet-changing loop is simple.
-/

namespace GridContour
open Relation Finset
open scoped Classical
abbrev P := ℤ × ℤ
abbrev B := ZMod 2
abbrev V := P × B

def size (u : P) := |u.1| + |u.2|
def good (S : Finset P) (x : P) :=
  (∃ u ∈ S, size (u-x) ≤ 2) ∧ (∃ v ∉ S, size (v-x) ≤ 2)
def adj (S : Finset P) (x y : P) :=
  good S x ∧ good S y ∧ size (y-x) = 1
def cut (x y : P) : Prop :=
  0 ≤ x.1 ∧ ((x.2 = -1 ∧ y.2 = 0) ∨ (x.2 = 0 ∧ y.2 = -1))
noncomputable def w (x y : P) : B := if cut x y then 1 else 0
def edge (S : Finset P) (u v : V) :=
  adj S u.1 v.1 ∧ v.2 = u.2 + w u.1 v.1

variable {S : Finset P}

lemma flip {u v : V} (h : edge S u v) : edge S v u := by
  obtain ⟨⟨hu,hv,hl⟩,he⟩ := h
  simp [size, abs_eq_max_neg] at hl
  have : cut v.1 u.1 ↔ cut u.1 v.1 := by simp only [cut]; omega
  refine ⟨⟨hv,hu,?_⟩,?_⟩
  · simp [size, abs_eq_max_neg]; omega
  · simp [he, w, this, add_assoc, CharTwo.add_self_eq_zero]

def reach (S : Finset P) (u : V) : Set V := {v | ReflTransGen (edge S) u v}

lemma same {u v : V} (h : edge S u v) : reach S u = reach S v := by
  ext a
  exact ⟨fun g => ReflTransGen.head (flip h) g, fun g => ReflTransGen.head h g⟩

lemma propagate (h : ∀ (x : P) (a b : B), ReflTransGen (edge S) (x,a) (x,b) → a = b) :
    ∃ c : P → B, ∀ x y, adj S x y → c y = c x + w x y := by
  let F (x : P) (a : B) := reach S (x,a)
  let A (x : P) := Set.range (F x)
  have hs (x : P) : ∃ b, F x b = Classical.epsilon (· ∈ A x) := Classical.epsilon_spec (p := (· ∈ A x)) ⟨_, 0, rfl⟩
  choose c hc using hs
  refine ⟨c, fun x y g => h y _ _ ?_⟩
  have ha : A x = A y := (congrArg Set.range (funext fun b => same ⟨g, rfl⟩ : F x = F y ∘ (· + w x y))).trans ((Equiv.addRight _).surjective.range_comp _)
  have hg : reach S (y,c y) = reach S (y,c x + w x y) := (hc y).trans (ha ▸ (hc x).symm.trans (same ⟨g,rfl⟩))
  exact (Set.ext_iff.1 hg _).2 ReflTransGen.refl

lemma shift (d : P) (F : P → B) (h : ∀ z, ¬ (z ∈ S ↔ z+d ∈ S) → F z = 0) :
    ∑ z ∈ S, F z = ∑ z ∈ S, F (z-d) :=
  sum_bij_ne_zero (fun z _ _ => z+d) (fun z hz hn => (not_imp_comm.1 (h z) hn).1 hz)
    (fun _ _ _ _ _ _ => add_right_cancel)
    (fun z hz hn => ⟨z-d, (not_imp_comm.1 (h _) hn).2 (by simpa), hn, sub_add_cancel z d⟩) (by simp)

abbrev E : P := (1,0)
abbrev N : P := (0,1)

lemma near {x z d : P} (g : ¬ (z ∈ S ↔ z+d ∈ S))
    (h₁ : size (z-x) ≤ 2) (h₂ : size (z+d-x) ≤ 2) : good S x := by
  by_cases h : z ∈ S
  · exact ⟨⟨z,h,h₁⟩,⟨z+d,fun e => g (iff_of_true h e),h₂⟩⟩
  · exact ⟨⟨z+d,Classical.byContradiction fun e => g (iff_of_false h e),h₂⟩,⟨z,h,h₁⟩⟩

lemma flux (c : P → B) (d v : P) (hv : size v = 1) (hd : size d = 1)
    (hdv : size (d+v) = 2)
    (hc : ∀ x y, adj S x y → c y = c x + w x y) :
    ∑ z ∈ S, (c z - c (z-v) - w (z-v) z) =
    ∑ z ∈ S, (c (z-d) - c (z-d-v) - w (z-d-v) (z-d)) := by
  apply shift d (fun z => c z - c (z-v) - w (z-v) z)
  intro z g
  have hh : adj S (z-v) z := by
    refine ⟨near g ?_ ?_, near g ?_ ?_, ?_⟩
    · simp [hv]
    · rw [show z+d-(z-v) = d+v by abel, hdv]
    · simp [size]
    · rw [show z+d-z = d by abel, hd]; decide
    · simpa using hv
  rw [hc _ _ hh]
  abel

lemma horiz (z : P) : w (z-E) z = 0 := by
  have hh : ¬cut (z-E) z := by simp [cut,E]; omega
  exact if_neg hh

lemma ray (z : P) : w (z-N) z - w (z-E-N) (z-E) = if z = 0 then (1 : B) else 0 := by
  have hw (u : P) : w (u-N) u = if 0 ≤ u.1 ∧ u.2 = 0 then 1 else 0 := by
    have hc : cut (u-N) u ↔ 0 ≤ u.1 ∧ u.2 = 0 := by simp [cut,N]; omega
    simp only [w,hc]
  rw [hw,hw]
  split <;> split <;> split <;> first | simp only [sub_zero,sub_self] <;> done | exfalso; simp only [Prod.ext_iff,E,Prod.fst_sub,Prod.snd_sub,Prod.fst_zero,Prod.snd_zero] at *; omega

lemma obstruction (h0 : (0:P) ∈ S) :
    ∃ (x : P) (a b : B), ReflTransGen (edge S) (x,a) (x,b) ∧ a ≠ b := by
  by_contra! h
  obtain ⟨c,hc⟩ := propagate h
  have hu := flux c E N (by decide) (by decide) (by decide) hc
  have hv := flux c N E (by decide) (by decide) (by decide) hc
  have hr : ∑ z ∈ S, (w (z-N) z - w (z-E-N) (z-E)) = 1 := by
    simp [ray,h0]
  simp only [horiz] at hv
  simp only [ sub_zero, sum_sub_distrib, show ∀ z : P, z-N-E = z-E-N by intro; abel] at hu hv hr
  have : (1 : B) = 0 := by
    rw [← hr]
    linear_combination hv - hu
  exact one_ne_zero this

def chain (S : Finset P) (n : ℕ) (p : ℕ → V) : Prop :=
  ∀ i, i < n → edge S (p i) (p (i+1))

lemma tracePath {u v : V} (h : ReflTransGen (edge S) u v) :
    ∃ (n : ℕ) (p : ℕ → V), chain S n p ∧ p 0 = u ∧ p n = v := by
  induction h with
  | refl => exact ⟨0,fun _ => u,by simp [chain],rfl,rfl⟩
  | @tail a b _ e ih =>
    obtain ⟨n,p,g,h0,hn⟩ := ih
    refine ⟨n+1,fun i => if i ≤ n then p i else b,?_,by simpa,by simp⟩
    intro i hi
    by_cases h : i = n
    · subst i
      simpa [hn] using e
    · simp [show i ≤ n by omega, show i+1 ≤ n by omega, g i (by omega)]

def oddPath (S : Finset P) (n : ℕ) : Prop :=
  ∃ p : ℕ → V, chain S n p ∧ (p 0).1 = (p n).1 ∧ (p 0).2 ≠ (p n).2

lemma trim {n : ℕ} {p : ℕ → V}
    (m : ∀ k, k < n → ¬ oddPath S k)
    (g : chain S n p) (e : (p 0).1 = (p n).1) (b : (p 0).2 ≠ (p n).2)
    {i j : ℕ} (hij : i < j) (hj : j < n) (eq : (p i).1 = (p j).1) : False := by
  by_cases sameBit : (p i).2 = (p j).2
  · have he : p i = p j := Prod.ext eq sameBit
    let q (k : ℕ) := if k ≤ i then p k else p (k+(j-i))
    have hq (k : ℕ) (hk : i ≤ k) : q k = p (k+(j-i)) := by
      by_cases h : k = i
      · subst k
        simpa [q,show i+(j-i) = j by omega]
      · simp [q,show ¬ k ≤ i by omega]
    have q0 : q 0 = p 0 := by simp [q]
    have qn : q (n-(j-i)) = p n := by rw [hq _ (by omega),Nat.sub_add_cancel (by omega)]
    apply m (n-(j-i)) (by omega)
    refine ⟨q,?_,by rwa [q0,qn],by rwa [q0,qn]⟩
    intro k hk
    by_cases h : k < i
    · simpa only [q,if_pos (show k ≤ i by omega),if_pos (show k+1 ≤ i by omega)] using g k (by omega)
    · rw [hq _ (by omega),hq _ (by omega),show k+1+(j-i) = k+(j-i)+1 by omega]
      exact g _ (by omega)
  · apply m (j-i) (by omega)
    refine ⟨fun k => p (i+k),?_,by simpa [show i+(j-i) = j by omega],by simpa [show i+(j-i) = j by omega]⟩
    intro k hk
    exact g (i+k) (by omega)

lemma circuit (h0 : (0:P) ∈ S) :
    ∃ (n : ℕ) (f : Fin (n+1) → P), Function.Injective f ∧
      (∀ i, adj S (f i) (f (i+1))) ∧
      Odd (univ.filter (fun i => cut (f i) (f (i+1)))).card := by
  obtain ⟨x,a,b,h,hne⟩ := obstruction h0
  obtain ⟨k,q,g,hq,hk⟩ := tracePath h
  obtain ⟨_ | n,⟨p,hp,e,t⟩,mi⟩ := Nat.findX (⟨k,q,g,by rw [hq,hk],by rwa [hq,hk]⟩ : ∃ n, oddPath S n)
  · exact (t rfl).elim
  let f (i : Fin (n+1)) := (p i).1
  have step (i : Fin (n+1)) : f (i+1) = (p (i+1)).1 := by
    unfold f
    rw [Fin.val_add_one]
    split
    · subst i
      exact e
    · rfl
  refine ⟨n,f,.of_lt_imp_ne fun i j l => trim mi hp e t l j.isLt,fun i => step i ▸ (hp _ i.isLt).1,?_⟩
  rw [← ZMod.natCast_eq_one_iff_odd, ← (by decide : ∀ a b : B, a ≠ b → b - a = 1) _ _ t, natCast_card_filter,
    ← sum_range_sub (fun k => (p k).2), ← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun i _ => by rw [step, (hp _ i.isLt).2]; exact (add_sub_cancel_left _ _).symm

end GridContour

open GridContour in
theorem OMA.solution : OMA.R_InscribedSquare_inscribed_square_problem_R2_H3_R3.H1 := by
  intro S h
  obtain ⟨n,f,hf,ha,hc⟩ := circuit h
  refine ⟨n,f,⟨hf,fun i => (ha i).2.2,?_⟩,fun i => (ha i).1⟩
  convert hc using 2
  congr 1
