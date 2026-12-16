import OMAReductions.R_arxiv_2506_22564_R1

-- Credit: @longvvy

open OMA.S_arxiv_2506_22564 OMA.R_arxiv_2506_22564_R1
open Finset

/-!
# Descent of efficiency along the ordered monomial basis

Restrict the interpolation nodes, then project both quadratic slots of
a fifth moment. E1 and E2 make the result symmetric in all five indices.
Transitivity of interpolation makes this an extension to the E1 kernel
at the larger rank.
-/

namespace MomentDescent

noncomputable section

variable {n r R : ℕ}

abbrev terms (n r : ℕ) := (monomialBasis n r).toFinset

abbrev quad (n r : ℕ) := (terms n r).filter fun b => degree b = 2

lemma mem_quad {b : Exponents n} :
    b ∈ quad n r ↔ InQuadraticBasis (r := r) b := by
  simp only [quad, terms, mem_filter, List.mem_toFinset, InQuadraticBasis]

lemma prefix_eq (n : ℕ) (h : r ≤ R) :
    monomialBasis n r = (monomialBasis n R).take r := by
  simp only [monomialBasis, List.take_take, min_eq_left h]

lemma prefix_sub (n : ℕ) (h : r ≤ R) :
    (monomialBasis n r).Sublist (monomialBasis n R) := by
  rw [prefix_eq n h]
  exact List.take_sublist _ _

lemma quad_mono (h : r ≤ R) {b : Exponents n} (hb : InQuadraticBasis (r := r) b) :
    InQuadraticBasis (r := R) b :=
  ⟨(prefix_sub n h).subset hb.1, hb.2⟩

lemma moment_mono (h : r ≤ R) {g : Exponents n} (hg : IsMomentVariable r g) :
    IsMomentVariable R g := by
  obtain ⟨a,b,i,ha,hb,rfl⟩ := hg
  exact ⟨a,b,i,quad_mono h ha,quad_mono h hb,rfl⟩

/-- Once a quadratic has entered the prefix, every lower term is present. -/
lemma lower_terms {q : Exponents n} (hq : InQuadraticBasis (r := r) q) :
    ∀ b : Exponents n, degree b < 2 → b ∈ monomialBasis n r := by
  let L : List (Exponents n) := 0 :: (List.finRange n).map variableExponent
  let U := (List.finRange n).flatMap fun i =>
    ((List.finRange n).filter fun j => i ≤ j).map fun j =>
      variableExponent i + variableExponent j
  have eq : monomialBasis n r = (L ++ U).take r := rfl
  have hlen : L.length ≤ r := by
    by_contra! h
    have hmem := hq.1
    rw [eq, List.take_append_of_le_length h.le] at hmem
    have hm := (List.take_sublist r L).subset hmem
    have h2 := hq.2
    rcases List.mem_cons.mp hm with e | hm
    · rw [e, degree_zero'] at h2
      contradiction
    · obtain ⟨i, _, e⟩ := List.mem_map.mp hm
      rw [← e, degree_ve] at h2
      contradiction
  intro b hb
  rw [eq, List.take_append, List.take_of_length_le hlen]
  apply List.mem_append_left
  rcases (show degree b = 0 ∨ degree b = 1 by omega) with h | h
  · rw [(degree_eq_zero_iff b).mp h]
    exact List.mem_cons_self
  obtain ⟨i, rfl⟩ := eq_ve_of_degree_one h
  exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, List.mem_finRange _, rfl⟩)

structure Frame (n r : ℕ) where
  z : Fin r → Fin n → ℂ
  w : Fin r → ℂ
  len : (monomialBasis n r).length = r
  nd : (monomialBasis n r).Nodup
  deg : ∀ b ∈ monomialBasis n r, degree b ≤ 2
  wt : ∀ k, w k ≠ 0
  det : (basisMatrix (r := r) (moment z w)).det ≠ 0

def ev (x : Fin n → ℂ) (b : Exponents n) := ∏ i, x i ^ b i

lemma Frame.inj (D : Frame n r) (f : Exponents n → ℂ)
    (hf : ∀ k, ∑ b ∈ terms n r, f b * ev (D.z k) b = 0) :
    ∀ b ∈ terms n r, f b = 0 :=
  (det_ne_zero_iff_inj D.z D.w D.len D.nd D.wt).mp D.det f hf

/-- Choose at most r spanning evaluation rows on the prefix and extend the
indexing to Fin r. Independence on the prefix will force full rank. -/
lemma select_rows (D : Frame n R) (h : r ≤ R) (hR : 0 < R) :
    ∃ d : Frame n r, ∃ σ : Fin r → Fin R, ∀ k, d.z k = D.z (σ k) := by
  classical
  have len : (monomialBasis n r).length = r := by
    rw [prefix_eq n h, List.length_take, D.len, min_eq_left h]
  have nd := D.nd.sublist (prefix_sub n h)
  let row : Fin R → BasisIndex n r → ℂ := fun k j =>
    ev (D.z k) ((monomialBasis n r).get j)
  obtain ⟨ι, a, ha, hs, hi⟩ := exists_linearIndependent' ℂ row
  let _ : Fintype ι := Fintype.ofInjective a ha
  have hc : Fintype.card ι ≤ r := by
    simpa [BasisIndex, len] using hi.fintype_card_le_finrank
  let e := (Fintype.equivFin ι).toEmbedding.trans (Fin.castLEEmb hc)
  let σ := Function.extend e a (fun _ => (⟨0,hR⟩ : Fin R))
  have wt : ∀ k : Fin r, (fun _ : Fin r => (1 : ℂ)) k ≠ 0 := fun _ => one_ne_zero
  refine ⟨⟨D.z ∘ σ, fun _ => 1, len, nd,
    fun b hb => D.deg b ((prefix_sub n h).subset hb), wt, ?_⟩, σ, fun _ => rfl⟩
  apply (det_ne_zero_iff_inj _ _ len nd wt).mpr
  intro v hv b hb
  let f : (BasisIndex n r → ℂ) → ℂ := fun x =>
    ∑ j, v ((monomialBasis n r).get j) * x j
  have zero : ∀ k, f (row k) = 0 := by
    intro k
    have hk : row k ∈ Submodule.span ℂ (Set.range (row ∘ a)) := by
      rw [hs]
      exact Submodule.subset_span (Set.mem_range_self k)
    generalize row k = x at hk ⊢
    induction hk using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      have t := hv (e i)
      rw [← sum_get_eq nd] at t
      simp only [Function.comp_apply, σ, e.injective.extend_apply] at t
      exact t
    | zero => simp [f]
    | add x y _ _ hx hy =>
      unfold f at hx hy ⊢
      simp only [Pi.add_apply, mul_add, sum_add_distrib, hx, hy, add_zero]
    | smul t x _ hx =>
      change f (t • x) = 0
      calc
        _ = t * f x := by
          simp only [f, Pi.smul_apply, smul_eq_mul, mul_sum]
          exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
        _ = 0 := by rw [hx, mul_zero]
  let u : Exponents n → ℂ := fun q => if q ∈ terms n r then v q else 0
  have sub : terms n r ⊆ terms n R := fun _ hq =>
    List.mem_toFinset.mpr ((prefix_sub n h).subset (List.mem_toFinset.mp hq))
  have hu : ∀ k, ∑ q ∈ terms n R, u q * ev (D.z k) q = 0 := by
    intro k
    rw [← sum_subset sub (fun q _ hn => by simp only [u, if_neg hn, zero_mul])]
    calc
      _ = ∑ q ∈ terms n r, v q * ev (D.z k) q :=
        sum_congr rfl fun q hq => by rw [show u q = v q from if_pos hq]
      _ = 0 := by rw [← sum_get_eq nd]; exact zero k
  simpa only [u, if_pos hb] using D.inj u hu b (sub hb)


namespace Frame

variable (D : Frame n r)

def coeff (q : Exponents n) : Exponents n → ℂ :=
  Classical.choose (interp_exists D.z D.w D.len D.nd D.wt D.det (fun k => ev (D.z k) q))

lemma interp (q : Exponents n) (k : Fin r) :
    ∑ b ∈ terms n r, D.coeff q b * ev (D.z k) b = ev (D.z k) q :=
  Classical.choose_spec (interp_exists D.z D.w D.len D.nd D.wt D.det
    (fun k => ev (D.z k) q)) k

lemma unique (q : Exponents n) (v : Exponents n → ℂ)
    (h : ∀ k, ∑ b ∈ terms n r, v b * ev (D.z k) b = ev (D.z k) q)
    (b : Exponents n) (hb : b ∈ terms n r) : D.coeff q b = v b := by
  apply sub_eq_zero.mp
  apply D.inj (fun a => D.coeff q a - v a) _ b hb
  intro k
  simp only [sub_mul, sum_sub_distrib, D.interp, h, sub_self]

lemma fixed {q : Exponents n} (hq : q ∈ monomialBasis n r)
    (b : Exponents n) (hb : b ∈ terms n r) :
    D.coeff q b = if q = b then 1 else 0 := by
  apply D.unique q (fun a => if q = a then 1 else 0) _ b hb
  intro k
  rw [sum_eq_single_of_mem q (List.mem_toFinset.mpr hq)]
  · simp
  · intro a _ ha
    simp [Ne.symm ha]

/-- Interpolate in the full prefix and retain the degree-two part.
We apply the coefficient vector directly to a test function. -/
def proj (q : Exponents n) (f : Exponents n → ℂ) :=
  ∑ b ∈ quad n r, D.coeff q b * f b

lemma proj_fixed {q : Exponents n} (hq : InQuadraticBasis (r := r) q)
    (f : Exponents n → ℂ) : D.proj q f = f q := by
  unfold proj
  rw [sum_eq_single_of_mem q (mem_quad.mpr hq)]
  · rw [D.fixed hq.1 q (List.mem_toFinset.mpr hq.1), if_pos rfl, one_mul]
  · intro b hb hn
    rw [D.fixed hq.1 b (mem_filter.mp hb).1, if_neg hn.symm, zero_mul]

lemma proj_congr {q : Exponents n} {f g : Exponents n → ℂ}
    (h : ∀ b, InQuadraticBasis (r := r) b → f b = g b) : D.proj q f = D.proj q g :=
  sum_congr rfl fun b hb => congrArg _ (h b (mem_quad.mp hb))

lemma proj_comm (a b : Exponents n) (f : Exponents n → Exponents n → ℂ) :
    D.proj a (fun x => D.proj b (fun y => f x y)) =
      D.proj b (fun y => D.proj a (fun x => f x y)) := by
  simp only [proj, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Transitivity first holds for full interpolation by evaluating on
the selected nodes. Low degree terms do not contribute to a quadratic. -/
lemma coeff_comp (B : Frame n R) (σ : Fin r → Fin R) (hs : ∀ k, D.z k = B.z (σ k))
    (q b : Exponents n) (hb : InQuadraticBasis (r := r) b) :
    D.coeff q b = ∑ a ∈ quad n R, B.coeff q a * D.coeff a b := by
  calc
    _ = ∑ a ∈ terms n R, B.coeff q a * D.coeff a b := by
      apply D.unique q (fun x => ∑ a ∈ terms n R, B.coeff q a * D.coeff a x) _ b
        (List.mem_toFinset.mpr hb.1)
      intro k
      simp only [sum_mul, mul_assoc]
      rw [sum_comm]
      simp_rw [← mul_sum, D.interp, hs]
      exact B.interp q (σ k)
    _ = _ := by
      symm
      apply sum_subset (filter_subset _ _)
      intro a ha hn
      have hne : degree a ≠ 2 := fun h => hn (mem_filter.mpr ⟨ha,h⟩)
      have hlt := lt_of_le_of_ne (B.deg a (List.mem_toFinset.mp ha)) hne
      have hne' : a ≠ b := fun h => hne (h ▸ hb.2)
      rw [D.fixed (lower_terms hb a hlt) b (List.mem_toFinset.mpr hb.1),
        if_neg hne', mul_zero]

lemma proj_comp (B : Frame n R) (σ : Fin r → Fin R) (hs : ∀ k, D.z k = B.z (σ k))
    (q : Exponents n) (f : Exponents n → ℂ) :
    B.proj q (fun a => D.proj a f) = D.proj q f := by
  simp only [proj, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun b hb => ?_
  rw [D.coeff_comp B σ hs q b (mem_quad.mp hb), sum_mul]
  exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

lemma row (y : Exponents n → ℂ) (η θ : Exponents n)
    (hη : degree η = 3) (hθ : degree θ = 2) :
    linearPart r (moment D.z D.w) y η θ =
      (basisMatrix (r := r) (moment D.z D.w)).det *
      (y (η + θ) - D.proj θ (fun b => y (η + b))) := by
  have hb : ∀ j : BasisIndex n r, degree ((monomialBasis n r).get j) ≤ 2 :=
    fun j => D.deg _ (List.get_mem _ _)
  rw [linearPart_eq _ _ η θ hb hη hθ (fun j => D.coeff θ ((monomialBasis n r).get j))
      ?_ (isUnit_iff_ne_zero.mpr D.det)]
  · unfold proj quad terms
    rw [sum_filter, ← sum_get_eq D.nd]
    congr 2
    refine sum_congr rfl fun j _ => ?_
    have h := hb j
    rw [degree_add, hη]
    by_cases he : degree ((monomialBasis n r).get j) = 2
    · rw [if_neg (by omega), if_pos he, mul_comm]
    · rw [if_pos (by omega), if_neg he, zero_mul]
  · intro i
    rw [moment_add]
    simp_rw [moment_add, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    have ht := D.interp θ k
    unfold ev terms at ht
    rw [← ht, mul_sum, mul_sum, ← sum_get_eq D.nd]
    exact sum_congr rfl fun j _ => by ring

end Frame


abbrev X (i : Fin n) := variableExponent i

lemma deg_pair (i j : Fin n) : degree (X i + X j) = 2 := by
  rw [degree_add, degree_ve, degree_ve]

lemma deg_triple {a : Exponents n} (ha : degree a = 2) (i : Fin n) :
    degree (a + X i) = 3 := by
  rw [degree_add, ha, degree_ve]

/-- Data from the small homogeneous system. For E2 the direct fifth
moment cancels even when its exponent is outside the allowed support. -/
structure Kernel (D : Frame n r) (y : Exponents n → ℂ) : Prop where
  first : SatisfiesE1 r (moment D.z D.w) y
  second : SatisfiesE2 r (moment D.z D.w) y

variable {D : Frame n r} {y : Exponents n → ℂ}

def slot (D : Frame n r) (y : Exponents n → ℂ) (a : Exponents n)
    (i : Fin n) (b : Exponents n) : ℂ :=
  D.proj b (fun t => y (a + X i + t))

lemma Kernel.swap_of_mem (K : Kernel D y) {a : Exponents n}
    (ha : InQuadraticBasis (r := r) a) (k i j : Fin n)
    (hi : InQuadraticBasis (r := r) (X k + X i)) :
    slot D y a i (X k + X j) = slot D y a j (X k + X i) := by
  unfold slot
  rw [D.proj_fixed hi, show a + X j + (X k + X i) = a + X i + (X k + X j) by ac_rfl]
  by_cases hj : InQuadraticBasis (r := r) (X k + X j)
  · exact D.proj_fixed hj _
  have hne : i ≠ j := by rintro rfl; contradiction
  have h := K.first a ha k (lower_terms ha _ (by rw [degree_ve]; decide)) i j hne hi hj
  rw [D.row y _ _ (deg_triple ha.2 i) (deg_pair k j), mul_eq_zero,
    or_iff_right D.det, sub_eq_zero] at h
  exact h.symm

lemma Kernel.swap_of_lt (K : Kernel D y) {a : Exponents n}
    (ha : InQuadraticBasis (r := r) a) (k i j : Fin n) (hij : i < j) :
    slot D y a i (X k + X j) = slot D y a j (X k + X i) := by
  by_cases hi : InQuadraticBasis (r := r) (X k + X i)
  · exact K.swap_of_mem ha k i j hi
  by_cases hj : InQuadraticBasis (r := r) (X k + X j)
  · exact (K.swap_of_mem ha k j i hj).symm
  have h := K.second a ha k (lower_terms ha _ (by rw [degree_ve]; decide)) i j hij hi hj
  rw [D.row y _ _ (deg_triple ha.2 i) (deg_pair k j),
    D.row y _ _ (deg_triple ha.2 j) (deg_pair k i),
    show a + X j + (X k + X i) = a + X i + (X k + X j) by ac_rfl] at h
  exact sub_right_inj.mp (mul_left_cancel₀ D.det h)

lemma Kernel.swap (K : Kernel D y) {a : Exponents n}
    (ha : InQuadraticBasis (r := r) a) (k i j : Fin n) :
    slot D y a i (X k + X j) = slot D y a j (X k + X i) := by
  rcases lt_trichotomy i j with h | h | h
  · exact K.swap_of_lt ha k i j h
  · rw [h]
  · exact (K.swap_of_lt ha k j i h).symm

/-- Project the two quadratic slots, preserving the middle variable. -/
def tensor (D : Frame n r) (y : Exponents n → ℂ) (a : Exponents n)
    (i : Fin n) (b : Exponents n) : ℂ :=
  D.proj a (fun t => slot D y t i b)

lemma tensor_flip (D : Frame n r) (y : Exponents n → ℂ)
    (a b : Exponents n) (i : Fin n) :
    tensor D y a i b = tensor D y b i a := by
  unfold tensor slot
  rw [D.proj_comm a b (fun x z => y (x + X i + z))]
  exact D.proj_congr fun z _ => D.proj_congr fun x _ =>
    congrArg y (by ac_rfl)

lemma Kernel.swap_right (K : Kernel D y) (a : Exponents n) (i j k : Fin n) :
    tensor D y a i (X j + X k) = tensor D y a j (X i + X k) := by
  rw [add_comm (X j) (X k), add_comm (X i) (X k)]
  exact D.proj_congr fun _ h => K.swap h k i j

lemma Kernel.swap_left (K : Kernel D y) (b : Exponents n) (i j k : Fin n) :
    tensor D y (X k + X j) i b = tensor D y (X k + X i) j b := by
  rw [tensor_flip D y _ b, tensor_flip D y (X k + X i) b]
  exact D.proj_congr fun _ h => K.swap h k i j

/-- Use lists only to descend the five ordered indices to exponents.
The value at any other length plays no role. -/
def five (D : Frame n r) (y : Exponents n → ℂ) : List (Fin n) → ℂ
  | [a,b,i,c,d] => tensor D y (X a + X b) i (X c + X d)
  | _ => 0

lemma Kernel.adjacent (K : Kernel D y) (p : List (Fin n)) (i j : Fin n)
    (s : List (Fin n)) :
    five D y (p ++ i :: j :: s) = five D y (p ++ j :: i :: s) := by
  rcases p with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, p⟩⟩⟩⟩
  · rcases s with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d,s⟩⟩⟩⟩ <;> try rfl
    simp only [List.nil_append, five, add_comm (X i) (X j)]
  · rcases s with _ | ⟨b, _ | ⟨c, _ | ⟨d,s⟩⟩⟩ <;> try rfl
    exact K.swap_left _ j i a
  · rcases s with _ | ⟨c, _ | ⟨d,s⟩⟩ <;> try rfl
    exact K.swap_right _ i j c
  · cases s with
    | nil => simp only [List.cons_append, List.nil_append, five, add_comm (X i) (X j)]
    | cons d s => rfl
  · rcases p with _ | ⟨e, _ | ⟨f, p⟩⟩ <;> rfl

lemma Kernel.perm (K : Kernel D y) {s t : List (Fin n)} (h : s.Perm t) :
    ∀ p, five D y (p ++ s) = five D y (p ++ t) := by
  induction h with
  | nil => exact fun _ => rfl
  | cons x _ ih =>
    intro p
    simpa only [List.append_assoc, List.singleton_append] using ih (p ++ [x])
  | swap x y s => exact fun p => K.adjacent p y x s
  | trans _ _ ih₁ ih₂ => exact fun p => (ih₁ p).trans (ih₂ p)


lemma count_five (a b i c d k : Fin n) :
    [a,b,i,c,d].count k = ((X a + X b) + (X c + X d) + X i) k := by
  simp only [List.count_cons, List.count_nil, beq_iff_eq, Pi.add_apply, X, ve_apply,
    eq_comm (a := k)]
  omega

/-- The two quadratic factors need not be basis monomials. This is
important for the out-of-basis column of a bordered determinant. -/
lemma Kernel.well_defined (K : Kernel D y) {a b a' b' : Exponents n} {i j : Fin n}
    (ha : degree a = 2) (hb : degree b = 2) (ha' : degree a' = 2) (hb' : degree b' = 2)
    (h : a + b + X i = a' + b' + X j) :
    tensor D y a i b = tensor D y a' j b' := by
  obtain ⟨k,l,_,rfl⟩ := eq_ve_add_ve_of_degree_two ha
  obtain ⟨s,t,_,rfl⟩ := eq_ve_add_ve_of_degree_two hb
  obtain ⟨u,v,_,rfl⟩ := eq_ve_add_ve_of_degree_two ha'
  obtain ⟨w,z,_,rfl⟩ := eq_ve_add_ve_of_degree_two hb'
  have hp : [k,l,i,s,t].Perm [u,v,j,w,z] := by
    apply List.perm_iff_count.mpr
    intro x
    rw [count_five, count_five]
    exact congrFun h x
  exact K.perm hp []

lemma Kernel.extend (K : Kernel D y) (R : ℕ) :
    ∃ Y : Exponents n → ℂ, (∀ g, ¬ IsMomentVariable R g → Y g = 0) ∧
      ∀ a b : Exponents n, ∀ i : Fin n, degree a = 2 → degree b = 2 →
        IsMomentVariable R (a + b + X i) → Y (a + b + X i) = tensor D y a i b := by
  classical
  have point (g : Exponents n) :
      ∃ v : ℂ, (¬ IsMomentVariable R g → v = 0) ∧
        ∀ a b : Exponents n, ∀ i : Fin n, degree a = 2 → degree b = 2 →
          IsMomentVariable R g → g = a + b + X i → v = tensor D y a i b := by
    by_cases hg : IsMomentVariable R g
    · obtain ⟨a,b,i,ha,hb,rfl⟩ := hg
      exact ⟨tensor D y a i b, fun h => (h ⟨a,b,i,ha,hb,rfl⟩).elim,
        fun _ _ _ hu hv _ e => K.well_defined ha.2 hb.2 hu hv e⟩
    · exact ⟨0, fun _ => rfl, fun _ _ _ _ _ h => (hg h).elim⟩
  choose Y hY using point
  exact ⟨Y, fun g => (hY g).1, fun a b i ha hb hg => (hY _).2 a b i ha hb hg rfl⟩

lemma tensor_fixed (D : Frame n r) (y : Exponents n → ℂ) {a b : Exponents n}
    (ha : InQuadraticBasis (r := r) a) (hb : InQuadraticBasis (r := r) b) (i : Fin n) :
    tensor D y a i b = y (a + b + X i) := by
  unfold tensor slot
  rw [D.proj_fixed ha, D.proj_fixed hb, add_right_comm]

lemma tensor_comp (D : Frame n r) (B : Frame n R) (σ : Fin r → Fin R)
    (hs : ∀ k, D.z k = B.z (σ k)) (y : Exponents n → ℂ)
    (a b : Exponents n) (i : Fin n) :
    B.proj b (fun q => tensor D y a i q) = tensor D y a i b := by
  simp_rw [tensor_flip D y a _ i]
  exact D.proj_comp B σ hs b (fun t => slot D y t i a)


/-- Every entry needed for E1 is on the prescribed support. In the
corner entry, regroup the factors so that the known pair is k,i. -/
lemma extend_first (D : Frame n r) (B : Frame n R) (σ : Fin r → Fin R)
    (hs : ∀ k, D.z k = B.z (σ k)) (y Y : Exponents n → ℂ)
    (hY : ∀ a b : Exponents n, ∀ i : Fin n, degree a = 2 → degree b = 2 →
      IsMomentVariable R (a + b + X i) → Y (a + b + X i) = tensor D y a i b) :
    SatisfiesE1 R (moment B.z B.w) Y := by
  intro a ha k _ i j _ hki _
  have hcorner : IsMomentVariable R (a + (X k + X j) + X i) :=
    ⟨a, X k + X i, j, ha, hki, by ac_rfl⟩
  rw [B.row Y _ _ (deg_triple ha.2 i) (deg_pair k j)]
  apply mul_eq_zero_of_right
  apply sub_eq_zero.mpr
  calc
    Y (a + X i + (X k + X j)) = tensor D y a i (X k + X j) := by
      rw [add_right_comm a (X i)]
      exact hY _ _ _ ha.2 (deg_pair k j) hcorner
    _ = B.proj (X k + X j) (fun q => tensor D y a i q) :=
      (tensor_comp D B σ hs y a _ i).symm
    _ = _ := by
      apply B.proj_congr
      intro b hb
      rw [add_right_comm a (X i)]
      exact (hY a b i ha.2 hb.2 ⟨a,b,i,ha,hb,rfl⟩).symm

/-- Descent only uses the order of the basis through the prefix
properties. The larger system needs E1 alone. -/
lemma descend (B : Frame n R) (hR : 0 < R) (hr : r ≤ R)
    (hB : ∀ Y : Exponents n → ℂ, (∀ g, ¬ IsMomentVariable R g → Y g = 0) →
      SatisfiesE1 R (moment B.z B.w) Y → Y = 0) :
    Efficient n r true := by
  obtain ⟨D, σ, hs⟩ := select_rows B hr hR
  refine ⟨D.z, D.w, D.wt, D.det, ?_⟩
  intro y hy h1 h2
  have K : Kernel D y := ⟨h1, h2 rfl⟩
  obtain ⟨Y, supp, agree⟩ := K.extend R
  have zero := hB Y supp (extend_first D B σ hs y Y agree)
  funext g
  by_cases hg : IsMomentVariable r g
  · have hg' := moment_mono hr hg
    obtain ⟨a,b,i,ha,hb,rfl⟩ := hg
    rw [← tensor_fixed D y ha hb i, ← agree a b i ha.2 hb.2 hg', zero]
  · exact hy g hg

end

end MomentDescent

theorem OMA.solution : OMA.R_arxiv_2506_22564_R1.H2 := by
  intro n r h
  obtain ⟨c, _, hcn, hr, z, w, hw, hd, hk⟩ := h
  let B : MomentDescent.Frame n (blockRank n c) :=
    ⟨z, w, length_basis n c hcn, nodup_basis n c hcn, basis_degree_le hcn, hw, hd⟩
  have hp : 0 < blockRank n c := by
    rw [blockRank_eq n c hcn]
    omega
  apply MomentDescent.descend B hp hr
  exact fun Y hY h1 => hk Y hY h1 (by intro h; contradiction)

