import OMAStatements.S_mo_322581
import Mathlib

open OMA.S_mo_322581

namespace OMA.P_mo_322581

def push (f : List Nat → List Nat) (c : CompChain) : CompChain :=
  c.map (fun p => (p.1, f p.2))

def pre (a : Nat) : CompChain → CompChain := push (List.cons a)

def front (a : Nat) : CompChain → CompChain :=
  push (fun l => match l with | [] => [] | b :: r => (a+b)::r)

@[simp] lemma coeff_append (c d : CompChain) (β : List Nat) :
    chainCoeff (c ++ d) β = chainCoeff c β + chainCoeff d β := by
  induction c with
  | nil => simp [chainCoeff]
  | cons p c ih => rcases p with ⟨k,l⟩; simp [chainCoeff, ih, add_assoc]

@[simp] lemma coeff_scale (s : Int) (c : CompChain) (β : List Nat) :
    chainCoeff (chainScale s c) β = s * chainCoeff c β := by
  induction c with
  | nil => simp [chainScale, chainCoeff]
  | cons p c ih =>
    rcases p with ⟨k,l⟩
    simp only [chainScale, List.map_cons, chainCoeff] at *
    rw [ih, mul_add]
    split <;> simp_all

@[simp] lemma coeff_weightmap (s : Int) (f : List Nat → List Nat) (c : CompChain) (β : List Nat) :
    chainCoeff (c.map (fun p => (s*p.1, f p.2))) β =
      s * chainCoeff (c.map (fun p => (p.1, f p.2))) β := by
  simpa [chainScale, List.map_map, Function.comp_def] using
    coeff_scale s (c.map (fun p => (p.1, f p.2))) β

@[simp] lemma coeff_negmap (f : List Nat → List Nat) (c : CompChain) (β : List Nat) :
    chainCoeff (c.map (fun p => (-p.1, f p.2))) β =
      -chainCoeff (c.map (fun p => (p.1, f p.2))) β := by
  simpa using coeff_weightmap (-1) f c β

@[simp] lemma coeff_pre (a : Nat) (c : CompChain) (β : List Nat) :
    chainCoeff (pre a c) β =
      match β with | [] => 0 | b::r => if a=b then chainCoeff c r else 0 := by
  induction c with
  | nil => cases β <;> simp [pre, push, chainCoeff]
  | cons p c ih =>
    rcases p with ⟨k,l⟩
    cases β with
    | nil => simp_all [pre, push, chainCoeff]
    | cons b r => by_cases h : a=b <;> simp_all [pre, push, chainCoeff]

@[simp] lemma push_append (f : List Nat → List Nat) (c d : CompChain) :
    push f (c++d) = push f c ++ push f d := by simp [push]

@[simp] lemma push_scale (f : List Nat → List Nat) (s : Int) (c : CompChain) :
    push f (chainScale s c) = chainScale s (push f c) := by
  simp [push, chainScale, List.map_map, Function.comp_def]

@[simp] lemma scale_append (s : Int) (c d : CompChain) :
    chainScale s (c++d) = chainScale s c ++ chainScale s d := by simp [chainScale]

@[simp] lemma scale_scale (s t : Int) (c : CompChain) :
    chainScale s (chainScale t c) = chainScale (s*t) c := by
  simp [chainScale, List.map_map, Function.comp_def, mul_assoc]

lemma signs (n : Nat) : altSign (n+1) = -altSign n := by
  unfold altSign
  split <;> split <;> (first | omega | decide)

lemma aux_cons (a b : Nat) (r : List Nat) (n : Nat) :
    barDiffAux (a::b::r) (n+1) =
      [(-1,(a+b)::r)] ++ chainScale (-1) (pre a (barDiffAux (b::r) n)) := by
  induction n with
  | zero => simp [barDiffAux, altSign, mergeAt, chainScale, pre, push]
  | succ n ih =>
    rw [barDiffAux, ih, barDiffAux]
    simp [pre, push, chainScale, mergeAt, signs (n+1), List.append_assoc]

lemma diff_cons (a b : Nat) (r : List Nat) :
    barDiffSingle (a::b::r) =
      [(-1,(a+b)::r)] ++ chainScale (-1) (pre a (barDiffSingle (b::r))) := by
  unfold barDiffSingle
  simp only [List.length_cons, Nat.add_sub_cancel]
  exact aux_cons a b r r.length

@[simp] lemma diff_app (c d : CompChain) :
    barDiff (c++d) = barDiff c ++ barDiff d := by
  induction c with
  | nil => rfl
  | cons p c ih => rcases p with ⟨k,l⟩; simp [barDiff, ih, List.append_assoc]

@[simp] lemma diff_scale (s : Int) (c : CompChain) :
    barDiff (chainScale s c) = chainScale s (barDiff c) := by
  induction c with
  | nil => rfl
  | cons p c ih => rcases p with ⟨k,l⟩; unfold chainScale at ih; simp [chainScale, barDiff, List.map_append, List.map_map, Function.comp_def, mul_assoc, ih]

@[simp] lemma hom_app (c d : CompChain) :
    barHomotopy (c++d) = barHomotopy c ++ barHomotopy d := by
  induction c with
  | nil => rfl
  | cons p c ih => rcases p with ⟨k,l⟩; simp [barHomotopy, ih, List.append_assoc]

@[simp] lemma hom_scale (s : Int) (c : CompChain) :
    barHomotopy (chainScale s c) = chainScale s (barHomotopy c) := by
  induction c with
  | nil => rfl
  | cons p c ih => rcases p with ⟨k,l⟩; unfold chainScale at ih; simp [chainScale, barHomotopy, List.map_append, List.map_map, Function.comp_def, mul_assoc, ih]

lemma nonempty_aux (a b : Nat) (r : List Nat) (n : Nat) :
    ∀ p ∈ barDiffAux (a::b::r) n, p.2 ≠ [] := by
  induction n with
  | zero => simp [barDiffAux]
  | succ n ih =>
    intro p hp
    simp only [barDiffAux, List.mem_append, List.mem_singleton] at hp
    rcases hp with h | rfl
    · exact ih p h
    · cases n <;> simp [mergeAt]

lemma diff_pre_coeff (a : Nat) (c : CompChain) (h : ∀ p ∈ c, p.2 ≠ []) (β : List Nat) :
    chainCoeff (barDiff (pre a c)) β =
      -chainCoeff (front a c) β - chainCoeff (pre a (barDiff c)) β := by
  induction c with
  | nil => simp [pre, front, push, barDiff, chainCoeff]
  | cons p c ih =>
    rcases p with ⟨k,l⟩
    have hn := h (k,l) (by simp)
    have ht : ∀ p ∈ c, p.2 ≠ [] := fun p hp => h p (by simp [hp])
    cases l with
    | nil => exact (hn rfl).elim
    | cons b r =>
      simp only [pre, front, push, List.map_cons, barDiff, diff_cons a b r]
      simp only [scale_append, coeff_append, coeff_scale, chainCoeff]
      have hi := ih ht
      unfold pre front push at hi
      rw [hi]
      simp [chainScale, List.map_append, List.map_map, Function.comp_def, chainCoeff]
      split <;> ring

lemma front_aux (a b : Nat) (r : List Nat) (n : Nat) :
    front a (barDiffAux (b::r) n) = barDiffAux ((a+b)::r) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [barDiffAux, front, push_append]
    change front a (barDiffAux (b::r) n) ++ front a [(altSign (n+1),mergeAt n (b::r))] = _
    rw [ih]
    cases r with
    | nil => cases n <;> rfl
    | cons d r =>
      cases n <;> simp [front, push, mergeAt, Nat.add_assoc]

lemma diff_single_coeff (c : CompChain) (β : List Nat) :
    chainCoeff (barDiff (chainScale 1 c)) β = chainCoeff (barDiff c) β := by simp

lemma d_sq_coeff (α β : List Nat) : chainCoeff (barDiff (barDiffSingle α)) β = 0 := by
  induction α generalizing β with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b r =>
      rw [diff_cons]
      simp only [diff_app, diff_scale, coeff_append, coeff_scale]
      change chainCoeff (chainScale (-1) (barDiffSingle ((a+b)::r)) ++ []) β +
        (-1) * chainCoeff (barDiff (pre a (barDiffSingle (b::r)))) β = 0
      have h : ∀ p ∈ barDiffSingle (b::r), p.2 ≠ [] := by
        cases r with
        | nil => simp [barDiffSingle, barDiffAux]
        | cons d r => exact nonempty_aux b d r _
      rw [diff_pre_coeff a _ h]
      have hf : front a (barDiffSingle (b::r)) = barDiffSingle ((a+b)::r) :=
        front_aux a b r _
      rw [hf, coeff_pre]
      cases β <;> simp [ih, chainCoeff]

lemma hom_pre (a : Nat) (c : CompChain) :
    barHomotopy (pre a c) =
      if a ≥ 2 then chainScale (-1) (pre 1 (pre (a-1) c)) else [] := by
  induction c with
  | nil => split <;> rfl
  | cons p c ih =>
    rcases p with ⟨k,l⟩
    unfold pre push chainScale at ih
    by_cases h : 2 ≤ a
    · simp [h] at ih
      simp [pre, push, barHomotopy, barHomotopySingle, chainScale, h, ih]
    · simp [h] at ih
      simp [pre, push, barHomotopy, barHomotopySingle, chainScale, h, ih]

lemma homotopy_coeff (m : Nat) (hm : m ≥ 2) (α : List Nat) (hα : IsComp m α)
    (β : List Nat) :
    chainCoeff (barDiff (barHomotopySingle α) ++ barHomotopy (barDiffSingle α)) β =
      chainCoeff [(1,α)] β := by
  rcases α with _ | ⟨a,l⟩
  · simp [IsComp, listSum] at hα; omega
  have ha : a ≥ 1 := hα.1 a (by simp)
  cases l with
  | nil =>
    have ha2 : a ≥ 2 := by have := hα.2; simp [listSum] at this; omega
    have he : 1+(a-1)=a := by omega
    simp [barHomotopySingle, ha2, barDiffSingle, barDiffAux, barDiff, barHomotopy, chainScale, altSign, mergeAt, chainCoeff, he]
  | cons b r =>
    have hb : b ≥ 1 := hα.1 b (by simp)
    by_cases ha2 : a ≥ 2
    · have he : 1+(a-1)=a := by omega
      have he' : (a+b)-1 = (a-1)+b := by omega
      have hab : a+b ≥ 2 := by omega
      rw [diff_cons, hom_app, hom_scale, hom_pre, if_pos ha2]
      simp only [barHomotopySingle, if_pos ha2, barDiff]
      rw [diff_cons 1 (a-1) (b::r), diff_cons (a-1) b r]
      simp [barHomotopy, barHomotopySingle, hab, he, he', pre, push, chainScale,
        List.map_append, List.map_map, Function.comp_def, chainCoeff]
      rw [coeff_negmap (fun l => 1 :: (a-1) :: l)]
      split <;> ring
    · have hea : a = 1 := by omega
      subst a
      have hab : 1+b ≥ 2 := by omega
      have he : 1+b-1=b := by omega
      rw [diff_cons, hom_app, hom_scale, hom_pre]
      simp [barHomotopySingle, barHomotopy, hab, he, chainScale, barDiff, chainCoeff]

lemma length_bound (α : List Nat) (h : ∀ x ∈ α, x ≥ 1) : α.length ≤ listSum α := by
  induction α with
  | nil => simp [listSum]
  | cons a r ih =>
    have ha := h a (by simp)
    have hr := ih (fun x hx => h x (by simp [hx]))
    simp [listSum]; omega

lemma one_comp (α : List Nat) : IsComp 1 α ↔ α = [1] := by
  constructor
  · intro h
    have hl := length_bound α h.1
    rw [h.2] at hl
    cases α with
    | nil => simp [IsComp, listSum] at h
    | cons a r =>
      cases r with
      | nil => simpa [IsComp, listSum] using h.2
      | cons b r => simp at hl
  · rintro rfl
    simp [IsComp, listSum]

lemma cancel_right (C : ChainComplex) (a b c : C.E)
    (h : C.add a c = C.add b c) : a = b := by
  have hh := congrArg (fun t => C.add t (C.neg c)) h
  simpa [C.add_assoc, C.add_neg, C.add_zero] using hh

lemma zero_add' (C : ChainComplex) (x : C.E) : C.add C.zero x = x := by
  apply cancel_right C _ _ (C.neg x)
  simp [C.add_assoc, C.add_neg, C.add_zero]

lemma neg_zero' (C : ChainComplex) : C.neg C.zero = C.zero := by
  simpa [zero_add'] using C.add_neg C.zero

lemma neg_add' (C : ChainComplex) (x : C.E) : C.add (C.neg x) x = C.zero := by
  apply cancel_right C _ _ (C.neg x)
  simp [C.add_assoc, C.add_neg, C.add_zero, zero_add']

lemma acyclic (C : ChainComplex) (N : Nat) (F : FiniteDecFilt C N) (H : GrAcyclic F) :
    ∀ x : C.E, C.d x = C.zero → ∃ y : C.E, x = C.d y := by
  have h : ∀ k l, l+k=N → ∀ x, F.mem l x → C.d x = C.zero → ∃ y, x=C.d y := by
    intro k
    induction k with
    | zero =>
      intro l hl x hx hd
      have : l=N := by omega
      subst l
      exact ⟨C.zero, (F.bot_eq x hx).trans C.d_zero.symm⟩
    | succ k ih =>
      intro l hl x hx hd
      obtain ⟨y,hy,hy'⟩ := H l (by omega) x hx (by rw [hd]; exact F.zero_mem _)
      obtain ⟨z,hz⟩ := ih (l+1) (by omega) _ hy' (by simp [C.d_add, C.d_neg,C.d_sq, hd, neg_zero', C.add_zero])
      refine ⟨C.add z y, ?_⟩
      rw [C.d_add, ← hz, C.add_assoc, neg_add', C.add_zero]
  intro x hx
  exact h N 0 (by omega) x (F.top_eq x) hx

lemma mem_mono (C : ChainComplex) (F : ExhaustiveIncFilt C) (a b : Nat)
    (h : a ≤ b) (x : C.E) (hx : F.mem a x) : F.mem b x := by
  induction b, h using Nat.le_induction with
  | base => exact hx
  | succ b h ih => exact F.monotone b x ih

lemma global_qi (C D : ChainComplex) (f : ChainMap C D) (FC : ExhaustiveIncFilt C)
    (FD : ExhaustiveIncFilt D) (H : ∀ p, StageQuasiIso f FC FD p) : IsQuasiIso f := by
  constructor
  · intro y hy
    obtain ⟨p,hp⟩ := FD.exhaustive y
    obtain ⟨x,_,hx,z,_,hz⟩ := (H p).1 y hp hy
    exact ⟨x,hx,z,hz⟩
  · intro x hx ⟨z,hz⟩
    obtain ⟨p,hp⟩ := FC.exhaustive x
    obtain ⟨q,hq⟩ := FD.exhaustive z
    obtain ⟨w,_,hw⟩ := (H (max p q)).2 x (mem_mono C FC p _ (le_max_left _ _) x hp) hx
      ⟨z,mem_mono D FD q _ (le_max_right _ _) z hq,hz⟩
    exact ⟨w,hw⟩

end OMA.P_mo_322581

open OMA.P_mo_322581

theorem OMA.solution : type_of% @OMA.S_mo_322581.main := by
  refine ⟨?_,⟨one_comp,homotopy_coeff,d_sq_coeff⟩,⟨acyclic,?_,global_qi⟩⟩
  · intro n hn
    have h : 1 ≥ 1 ∧ n-1 ≥ 1 ∧ 1+(n-1)=n := by omega
    simp [grDeconcatCoeff, deconcatCoeff, h]
  · intro m α h
    rw [← h.2]
    exact length_bound α h.1
