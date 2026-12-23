import OMAStatements.S_mo_364159

/-!
# Arbitrarily many factors in the same homotopy type with distinct p₁
Source: https://mathoverflow.net/questions/364159/a-homotopy-equivalence-from-a-variety-to-itself-that-is-not-homotopic-to-a-homeo
Credit: @Cameron-Lyons

Yes. Two factors suffice. More generally for each n ≥ 2 we construct
a simply connected smooth projective product on which all n! permutations
are realized up to homotopy, and every nonidentity permutation gives a
self homotopy equivalence that is not homotopic to a homeomorphism.

The switching idea is due to Ben Wieland in a comment on the question.
For a related pair of different threefolds see Ian Agol's answer
https://mathoverflow.net/a/370817 pointing to Libgober and Wood,
Differentiable structures on complete intersections I, Topology 21
(1982), 469–482, Example 9.2, doi:10.1016/0040-9383(82)90024-6.
Here we construct our own multidegrees uniformly in n and obstruct
the homotopy classes on a single variety.

Here is the dictionary for the Lean statement. For a list d of r
degrees take a transverse intersection of r hypersurfaces of these
degrees in complex projective (3+r)-space. General equations suffice
by Bertini. Lefschetz gives simple connectivity and H² = ℤ x with x
the hyperplane class. The integral of x³ is the total degree, so
x² is nonzero also over ℚ. The tangent-normal sequence gives the total
Chern class (1+x)^(4+r) / ∏(1+d_j x). Thus writing s_a = 4 − weight a d,
the first Pontryagin class is s₂ x² and the Euler characteristic is
(∏ d_j)(s₁³ − 3 s₁ s₂ + 2 s₃)/6. The odd-degree theorem of Libgober
and Wood identifies the homotopy type of these threefolds by total
degree and Euler characteristic. See also Fang, Topology of complete
intersections, Comment. Math. Helv. 72 (1997), p. 467. In dimension
three the prime restriction excludes only 2.

Take k = n−1, t = 2k+1. Both blocks have the same product and
first weight. Replacing right by left changes the second and third
weights by 64 and 3552 − 4320t³ respectively. Adjoin one common
degree making s₁ = 37 − 45t³. These two changes then cancel in
the Euler number. This gives n different values of s₂ in one
homotopy type. In particular for n = 2 the common degree added is
773, and the p₁ coefficients are −626668 and −626732.

Write X_i for the resulting factors, V = ∏ X_i. This is a smooth
projective variety by Segre and is simply connected. Choose homotopy
equivalences e_i from X_{σ(i)} to X_i, possible by the classification
just quoted. The Lean construction sends x to the tuple e_i(x_{σ(i)}).
It also computes the restriction from factor σ(i) to factor i for
every map homotopic to this one. It is homotopic to e_i. The induced
map on H² of such a slice is multiplication by a unit.

Suppose a homeomorphism g were homotopic to this equivalence. Write
g*(x_i) = ∑ A_ij x_j. By Künneth these are integral bases and A is
unimodular. Restricting to the j-th axis gives precisely the entry
A_ij. Since x_i⁴ vanishes, the coefficient of x_j² x_l² for j ≠ l
in its image is zero. This coefficient is 6 A_ij² A_il², using
the rational Künneth summands. By Novikov's topological invariance
of rational Pontryagin classes g* preserves the sum ∑ s₂(i) x_i².
Equating the components on the individual axes gives exactly the
final equations of homeoConstraints. The proof checks that all the
integral matrices satisfying these constraints are diagonal signs.
This contradicts the unit entries on the σ slices unless σ is the
identity. The signs themselves are realizable by choosing the smooth
complete intersections over ℝ and using coordinatewise conjugation
on selected factors. Indeed the smooth locus is a nonempty Zariski
open set in the parameter space and real tuples are Zariski dense.

Thus the coordinate obstruction excludes every homeomorphism, with
no assumption that it splits as a product. The geometric dictionary
and classical theorems in this header are external to Lean. The
proof below verifies the families, all integer constraints, the
topological product construction and its entire homotopy class on
the indicated slices.
-/

namespace OMA.S_mo_364159

open Function Set ContinuousMap
open scoped Classical BigOperators Topology

noncomputable section

/-! ## Two blocks of eleven degrees -/

def leftBlock (t : ℕ) : Multi :=
  [5,5,27,5*t,5*t,21*t,33*t,5*t,5*t,21*t,33*t]

def rightBlock (t : ℕ) : Multi :=
  [3,9,25,3*t,11*t,15*t,35*t,3*t,11*t,15*t,35*t]

def copies (b : Multi) : ℕ → Multi
  | 0 => []
  | k + 1 => b ++ copies b k

def scale (k : ℕ) := 2*k + 1

def extra (k : ℕ) := 2 * (180*k^3 + 142*k^2 + 58*k + 6) + 1

def family (k i : ℕ) : Multi :=
  extra k :: (copies (leftBlock (scale k)) i ++ copies (rightBlock (scale k)) (k-i))

lemma weight_add (r : ℕ) (b c : Multi) :
    weight r (b ++ c) = weight r b + weight r c := by
  simp [weight]

lemma weight_cons (r x : ℕ) (b : Multi) :
    weight r (x :: b) = ((x : ℤ)^r - 1) + weight r b := by
  simp [weight]

lemma weight_copies (r : ℕ) (b : Multi) (k : ℕ) :
    weight r (copies b k) = (k : ℤ) * weight r b := by
  induction k with
  | zero => simp [weight,copies]
  | succ k ih =>
    rw [copies,weight_add,ih,Nat.cast_succ]
    ring

lemma prod_copies (b : Multi) (k : ℕ) : (copies b k).prod = b.prod ^ k := by
  induction k with
  | zero => simp [copies]
  | succ k ih => rw [copies,List.prod_append,ih,pow_succ']

/-! ## Odd multidegrees without linear factors -/

def allowed (b : Multi) := ∀ x ∈ b, 3 ≤ x ∧ Odd x

lemma allowed_copies {b : Multi} (h : allowed b) (k : ℕ) : allowed (copies b k) := by
  induction k with
  | zero => simp [allowed,copies]
  | succ k ih =>
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h x hx
    · exact ih x hx

lemma scale_odd (k : ℕ) : Odd (scale k) := ⟨k,rfl⟩

lemma scaled_allowed (k a : ℕ) (ha : 3 ≤ a) (ho : Odd a) :
    3 ≤ a * scale k ∧ Odd (a * scale k) :=
  ⟨ha.trans (Nat.le_mul_of_pos_right _ (by unfold scale; omega)),ho.mul (scale_odd k)⟩

lemma left_allowed (k : ℕ) : allowed (leftBlock (scale k)) := by
  simp only [allowed,leftBlock,List.forall_mem_cons]
  have hs := scaled_allowed k
  simp [hs 5 (by decide) (by norm_num [Nat.odd_iff]),
    hs 21 (by decide) (by norm_num [Nat.odd_iff]),
    hs 33 (by decide) (by norm_num [Nat.odd_iff])]
  norm_num [Nat.odd_iff]

lemma right_allowed (k : ℕ) : allowed (rightBlock (scale k)) := by
  simp only [allowed,rightBlock,List.forall_mem_cons]
  have hs := scaled_allowed k
  simp [hs 3 (by decide) (by norm_num [Nat.odd_iff]),
    hs 11 (by decide) (by norm_num [Nat.odd_iff]),
    hs 15 (by decide) (by norm_num [Nat.odd_iff]),
    hs 35 (by decide) (by norm_num [Nat.odd_iff])]
  norm_num [Nat.odd_iff]

lemma family_allowed (k i : ℕ) : oddDegrees (family k i) := by
  refine ⟨List.cons_ne_nil _ _,?_⟩
  intro x hx
  rcases List.mem_cons.mp hx with h | h
  · subst x
    exact ⟨by unfold extra; omega,_,rfl⟩
  rcases List.mem_append.mp h with h | h
  · exact allowed_copies (left_allowed k) i x h
  · exact allowed_copies (right_allowed k) (k-i) x h

/-! ## Matching products and controlled differences of power sums -/

lemma no_weight (r : ℕ) : weight r [] = 0 := rfl

lemma block_product (t : ℕ) : (leftBlock t).prod = (rightBlock t).prod := by
  simp only [leftBlock,rightBlock,List.prod_cons,List.prod_nil]
  ring

lemma block_linear_left (t : ℕ) : weight 1 (leftBlock t) = 26 + 128 * t := by
  simp only [leftBlock,weight_cons,no_weight,Nat.cast_mul,Nat.cast_ofNat]
  ring

lemma block_linear_right (t : ℕ) : weight 1 (rightBlock t) = 26 + 128 * t := by
  simp only [rightBlock,weight_cons,no_weight,Nat.cast_mul,Nat.cast_ofNat]
  ring

lemma block_square (t : ℕ) :
    weight 2 (leftBlock t) = weight 2 (rightBlock t) + 64 := by
  simp only [leftBlock,rightBlock,weight_cons,no_weight,Nat.cast_mul,Nat.cast_ofNat]
  ring

lemma block_cube (t : ℕ) : weight 3 (leftBlock t) =
    weight 3 (rightBlock t) + 3552 - 4320 * (t : ℤ)^3 := by
  simp only [leftBlock,rightBlock,weight_cons,no_weight,Nat.cast_mul,Nat.cast_ofNat]
  ring

lemma family_prod {k i : ℕ} (hi : i ≤ k) : (family k i).prod =
    extra k * (rightBlock (scale k)).prod ^ k := by
  rw [family,List.prod_cons,List.prod_append,prod_copies,prod_copies,block_product,
    ← pow_add,Nat.add_sub_of_le hi]

lemma family_weight (r : ℕ) {k i : ℕ} (hi : i ≤ k) :
    weight r (family k i) = (extra k : ℤ)^r - 1 + (i : ℤ) * weight r (leftBlock (scale k)) +
      ((k : ℤ) - i) * weight r (rightBlock (scale k)) := by
  rw [family,weight_cons,weight_add,weight_copies,weight_copies,Nat.cast_sub hi,add_assoc]

/-! ## Euler cancellation and a progression of Pontryagin coefficients -/

lemma family_first {k i : ℕ} (hi : i ≤ k) :
    first (family k i) = 37 - 45*(scale k : ℤ)^3 := by
  rw [first,family_weight 1 hi,block_linear_left,block_linear_right]
  simp only [extra,scale,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
  ring

lemma family_p {k i : ℕ} (hi : i ≤ k) :
    pontryagin (family k i) = pontryagin (family k 0) - 64 * (i : ℤ) := by
  unfold pontryagin
  rw [family_weight 2 hi,family_weight 2 (Nat.zero_le k),block_square]
  norm_num
  ring

lemma family_cube {k i : ℕ} (hi : i ≤ k) :
    weight 3 (family k i) = weight 3 (family k 0) +
      (3552 - 4320 * (scale k : ℤ)^3) * (i : ℤ) := by
  rw [family_weight 3 hi,family_weight 3 (Nat.zero_le k),block_cube]
  norm_num
  ring

lemma family_euler {k i : ℕ} (hi : i ≤ k) :
    euler6 (family k i) = euler6 (family k 0) := by
  unfold euler6
  rw [family_prod hi,family_prod (Nat.zero_le k),family_first hi,family_first (Nat.zero_le k),
    family_p hi,family_cube hi]
  congr 1
  ring

def degrees {n : ℕ} (i : Fin n) := family (n-1) i.val

lemma common {n : ℕ} (i j : Fin n) : sameType (degrees i) (degrees j) := by
  have hi : i.val ≤ n-1 := by omega
  have hj : j.val ≤ n-1 := by omega
  exact ⟨(family_prod hi).trans (family_prod hj).symm,
    (family_euler hi).trans (family_euler hj).symm⟩

lemma distinct {n : ℕ} : Injective (fun i : Fin n => pontryagin (degrees i)) := by
  intro i j h
  change pontryagin (family (n-1) i.val) = pontryagin (family (n-1) j.val) at h
  rw [family_p (by omega : i.val ≤ n-1),family_p (by omega : j.val ≤ n-1)] at h
  exact Fin.ext (by omega)

/-! ## The fourth-power relations force signed permutations -/

section

variable {n : ℕ} {A : Rows n}

lemma off_row (h : fourth A) (i j : Fin n) (hij : A i j ≠ 0)
    (k : Fin n) (hk : k ≠ j) : A i k = 0 := by
  have hz := h i j k hk.symm
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 hij)))

lemma one_entry (h : fourth A) (s : Surjective (action A)) (i : Fin n) :
    ∃ j, A i j ^ 2 = 1 ∧ ∀ k, k ≠ j → A i k = 0 := by
  obtain ⟨v,hv⟩ := s (fun _ => 1)
  have hi : ∑ j, A i j * v j = 1 := congrFun hv i
  obtain ⟨j,hj⟩ : ∃ j, A i j ≠ 0 := by
    by_contra! hz
    simp [hz] at hi
  have hr := off_row h i j hj
  refine ⟨j,?_,hr⟩
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)
    (fun k _ hk => by rw [hr k hk,zero_mul])] at hi
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hi with hp | hm
  · norm_num [hp.1]
  · norm_num [hm.1]

lemma all_columns (h : Injective (action A)) {f : Fin n → Fin n}
    (hf : ∀ i k, k ≠ f i → A i k = 0) : Surjective f := by
  intro j
  by_contra! hj
  let v : Fin n → ℤ := fun k => if k = j then 1 else 0
  have he : action A v = action A 0 := by
    funext i
    unfold action
    apply Finset.sum_congr rfl
    intro k _
    by_cases he : k = j
    · subst k
      simp [hf i j (hj i).symm]
    · simp [v,he]
  have hq := congrFun (h he) j
  simp [v] at hq

lemma signed (hb : Bijective (action A)) (h : fourth A) :
    ∃ σ : Equiv.Perm (Fin n), (∀ i, A i (σ i) ^ 2 = 1) ∧
      ∀ i k, k ≠ σ i → A i k = 0 := by
  choose f hu hf using one_entry h hb.2
  have hs := all_columns hb.1 hf
  exact ⟨Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hs,hs⟩,hu,hf⟩

end

/-! ## Preserving the first Pontryagin class removes all permutations -/

section

variable {n : ℕ} {A : Rows n} {D : Fin n → Multi}

lemma signs_of_constraints (hd : Injective (fun i => pontryagin (D i)))
    (ha : homeoConstraints D A) : diagonalSigns A := by
  obtain ⟨σ,hσ,hzero⟩ := signed ha.1 ha.2.1
  have hs : ∀ i, σ i = i := by
    intro i
    apply hd
    have he := ha.2.2 (σ i)
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hj => by
      rw [hzero j (σ i) (fun h => hj (σ.injective h.symm)),zero_pow (by decide),mul_zero]),
      hσ,mul_one] at he
    exact he.symm
  constructor
  · intro i
    simpa only [hs] using hσ i
  · intro i j hij
    exact hzero i j (by rw [hs]; exact hij.symm)

lemma signs_constraints (D : Fin n → Multi) (h : diagonalSigns A) :
    homeoConstraints D A := by
  have he (v : Fin n → ℤ) (i : Fin n) : action A v i = A i i * v i := by
    exact Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
      (fun j _ hj => by rw [h.2 i j hj.symm,zero_mul])
  have hi : Involutive (action A) := by
    intro v
    funext i
    rw [he,he,← mul_assoc,← sq,h.1,one_mul]
  refine ⟨hi.bijective,?_,?_⟩
  · intro i j k hjk
    by_cases hij : i = j
    · subst i
      simp [h.2 j k hjk]
    · simp [h.2 i j hij]
  · intro j
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (fun i _ hi =>
      by simp [h.2 i j hi]),h.1,mul_one]

lemma obstruction (hd : Injective (fun i => pontryagin (D i)))
    {σ : Equiv.Perm (Fin n)} (hσ : σ ≠ Equiv.refl _) (A : Rows n)
    (ha : ∀ i, A i (σ i) ^ 2 = 1) : ¬homeoConstraints D A := by
  intro h
  apply hσ
  apply Equiv.ext
  intro i
  change σ i = i
  by_contra hi
  have hz := (signs_of_constraints hd h).2 i (σ i) (Ne.symm hi)
  have hn := ha i
  simp [hz] at hn

end

/-! ## Realization by homotopy equivalences and the slice obstruction -/

section

variable {n : ℕ} {D : Fin n → Multi}

lemma realizes (hd : Injective (fun i => pontryagin (D i)))
    {σ : Equiv.Perm (Fin n)} (hσ : σ ≠ Equiv.refl _) : obstructed D σ := by
  refine ⟨obstruction hd hσ,?_⟩
  intro X _ _ e
  let F := (Homeomorph.piCongrLeft (Y := X) σ).symm.toHomotopyEquiv.trans
    (HomotopyEquiv.piCongrRight e)
  refine ⟨F,fun _ _ => rfl,?_⟩
  intro g hg A ha
  apply obstruction hd hσ
  intro i
  let p := fun j => Classical.choice (inferInstance : Nonempty (X j))
  apply ha p i (σ i) (e i)
  have he : slice X F.toFun p i (σ i) = (e i).toFun := by
    ext x
    change e i (Function.update p (σ i) x (σ i)) = e i x
    rw [Function.update_self]
  rw [← he]
  exact .comp (.refl _) (.comp hg.symm (.refl _))

lemma no_identity (D : Fin n → Multi) : ¬obstructed D (Equiv.refl _) := by
  intro h
  let A : Rows n := fun i j => if i = j then 1 else 0
  have ha : diagonalSigns A := by
    refine ⟨fun i => ?_,fun i j hij => ?_⟩
    · simp [A]
    · simp [A,hij]
  exact h.1 A ha.1 (signs_constraints D ha)

lemma transposition (hn : 2 ≤ n) : ∃ σ : Equiv.Perm (Fin n), σ ≠ Equiv.refl _ := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  refine ⟨Equiv.swap a b,?_⟩
  intro hs
  have he : b = a := (Equiv.swap_apply_left a b).symm.trans (Equiv.congr_fun hs a)
  exact (by decide : (1 : ℕ) ≠ 0) (congrArg Fin.val he)

end

end

end OMA.S_mo_364159

open OMA.S_mo_364159

theorem OMA.solution : type_of% @OMA.S_mo_364159.main := by
  intro n hn
  obtain ⟨σ,hσ⟩ := transposition hn
  refine ⟨degrees,fun _ => family_allowed _ _,common,distinct,
    fun _ => ⟨signs_of_constraints distinct,signs_constraints _⟩,
    ⟨σ,realizes distinct hσ⟩,?_⟩
  intro τ
  exact ⟨fun h ht => no_identity degrees (ht ▸ h),realizes distinct⟩
