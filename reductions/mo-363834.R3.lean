import OMAStatements.S_mo_363834

/-!
# Circular arrangements with distinct adjacent sums

Sun asks whether each subset of size greater than two in a finite abelian
group of odd order can be arranged around a circle with all neighboring
sums distinct. We prove the registered property for every subset of size
at most eight. For eight, the sole condition on the ambient abelian group
needed by the certificate is injectivity of multiplication by eight.
The full three-dimensional binary cube illustrates the role of this
hypothesis. Its eight edges would have only seven available nonzero sums.

Each node tries one cyclic ordering of the labels. A collision is an
integer relation among four labels. Either an earlier case already
excludes the collected relations after a relabelling, or a certified
linear combination implies 8 times one label equals 8 times another.
The eight-element certificate uses 84 nodes. All the integer identities,
symmetries and enumeration steps are checked in the Lean kernel.

The table stores the four endpoints of two edges in four base-eight
digits, least significant first. The first two inputs have coefficient
+1 and the remaining two have coefficient -1. A permutation likewise
stores its images from least to most significant. Pairs of edges are
listed in order of increasing second index, then increasing first index.
A left branch names an earlier exclusion and a permutation. A right
branch gives two unequal inputs and the coefficients for the current
collision followed by earlier assumptions. Missing coefficients are zero.

We also prove the result for every arithmetic progression, for every
length and every possible period. More generally, suppose the points can
be labelled 0 through n-1 so that equal pair sums of points give equal
sums of labels modulo an odd M at least n. An ordering exists for any
such labelling. Only this forward implication is needed. A progression
admits a labelling by its indices modulo the order of its common difference.

For odd n, the natural ordering works. For n=2k and M at least 2k+3,
swap the entries at indices k and k+1. The remaining case M=2k+1 is
a cyclic group with one point removed after translation. In residues
modulo 2k+1, put t=floor(k/2). List t+1,...,k,1,...,t, then take the
negatives in the same order. The closing edges of the two halves have
sums -1 and 1. The ordinary interior sums are signed values of 2r+1,
with one pair omitted and replaced by the signed values of k+1. All
nonzero residues occur once. Subtracting one translates this cycle
onto the interval from zero to 2k-1.

The dense cyclic case belongs to the classical R-harmonious group
problem studied by Beals, Gallian, Headley and Jungreis, Harmonious
groups, Journal of Combinatorial Theory Series A 56 (1991), 223–238.
We give an explicit construction and prove it in Lean. For the full
conjecture the outstanding cases now have at least nine points and
admit no such modular interval labelling.

Credit: Zhi-Wei Sun posed the conjecture and cited Yu-Xuan Ji's tests
on groups of order below 30. marbin2050 submitted cases through six
in PR 124539. Johnzz4-bot reported seven in arbitrary abelian groups
and, crediting dtcrb, odd-cardinality subsets of finite cyclic groups.
The latter result also applies inside cyclic subgroups after translation.
Our eight-element certificate was independently derived.

https://mathoverflow.net/questions/363834
https://arxiv.org/abs/1309.1679
https://github.com/lefttosolve2/open-math-agents/pull/124539
-/

namespace CircularSums

theorem relabel {X : Type} [AddCommGroup X] {n : ℕ} (v : Fin n → X)
    (no : ¬ ∃ f : Fin n → Fin n, Function.Injective f ∧ Function.Injective
      (fun i => v (f i) + v (f (finRotate n i))))
    (p : Fin n → Fin n) (pi : Function.Injective p) :
    ¬ ∃ f : Fin n → Fin n, Function.Injective f ∧ Function.Injective
      (fun i => (v ∘ p) (f i) + (v ∘ p) (f (finRotate n i))) := by
  rintro ⟨f,fi,h⟩
  exact no ⟨p ∘ f,pi.comp fi,h⟩

end CircularSums

namespace CircularSums

theorem coordinate {X : Type} [AddCommGroup X] {n : ℕ} (v : Fin n → X)
    (u : Fin n) (a : ℤ) : (∑ q : Fin n, (if q=u then a else 0) • v q)=a • v u := by
  classical
  simp [ite_smul]

/-- A linear combination of vanishing rows vanishes in every abelian group. -/
theorem weighted_rows {X : Type} [AddCommGroup X] {n : ℕ}
    (v : Fin n → X) (row : ℕ → Fin n → ℤ) (cs : List (ℕ × ℤ))
    (zero : ∀ c∈cs, (∑ q, row c.1 q • v q)=0) :
    (∑ q, ((cs.map (fun c => c.2 * row c.1 q)).sum) • v q)=0 := by
  induction cs with
  | nil => simp
  | cons c l ih =>
    simp only [List.map_cons,List.sum_cons,add_smul,Finset.sum_add_distrib,mul_smul,←Finset.smul_sum]
    rw [zero c (by simp), ih (fun a ha => zero a (by simp [ha]))]
    simp

/-- Transport a vanishing row across an injective relabelling and a possible change of sign. -/
theorem relabel_row {X : Type} [AddCommGroup X] {n : ℕ} (v : Fin n → X)
    (a b : Fin n → ℤ) (p : Fin n → Fin n) (pi : Function.Injective p)
    (law : (∑ q, b q • v q)=0)
    (same : (∀ q, a q=b (p q)) ∨ (∀ q, a q= -b (p q))) :
    (∑ q, a q • (v ∘ p) q)=0 := by
  let e : Equiv.Perm (Fin n) := Equiv.ofBijective p ⟨pi,Finite.surjective_of_injective pi⟩
  have h : (∑ q, b (p q) • v (p q))=0 := (Equiv.sum_comp e (fun q => b q • v q)).trans law
  rcases same with same|opposite
  · simpa only [same,Function.comp_apply] using h
  · simp only [opposite,Function.comp_apply,neg_smul,Finset.sum_neg_distrib,h,neg_zero]

/-- Each tried ordering either works or supplies a collision between two edge sums.
The table either reduces that collision to an earlier case or certifies equality of two inputs. -/
theorem checked_node {X : Type} [AddCommGroup X] {n : ℕ} [NeZero n]
    (cancel : Function.Injective (fun x : X => (8:ℤ) • x))
    (row : ℕ → Fin n → ℤ) (perm : ℕ → Fin n → Fin n) :
    let rejects (rs : List ℕ) := ∀ v : Fin n → X, Function.Injective v →
      (¬ ∃ f : Fin n → Fin n, Function.Injective f ∧ Function.Injective
        (fun i => v (f i)+v (f (finRotate n i)))) →
      (∀ a∈rs, (∑ q, row a q • v q)=0) → False
    ∀ (rs : List ℕ) (order : ℕ)
      (bs : Array (ℕ × ((ℕ × ℕ) ⊕ (Fin n × Fin n × List ℤ))))
      (deps : List {d : List ℕ // rejects d}),
      Function.Injective (perm order) →
      (∀ i j : Fin n, i<j →
        let info := bs[j.val*(j.val-1)/2+i.val]!
        let z := info.1
        (∀ q, row z q=(if q=perm order i then 1 else 0)+(if q=perm order (finRotate n i) then 1 else 0)-
          (if q=perm order j then 1 else 0)-(if q=perm order (finRotate n j) then 1 else 0)) ∧
        info.2.elim
          (fun c => decide (c.1<deps.length) && (decide (Function.Injective (perm c.2)) &&
            ((deps.map Subtype.val)[c.1]!).all (fun a => (z::rs).any (fun b => decide
              ((∀ q, row a q=row b (perm c.2 q)) ∨ (∀ q, row a q= -row b (perm c.2 q)))))))
          (fun c => decide (c.1≠c.2.1 ∧ ∀ q : Fin n,
            (((z::rs).zip c.2.2).map (fun a => a.2*row a.1 q)).sum =
              (if q=c.1 then 8 else 0)-(if q=c.2.1 then 8 else 0)))=true) →
      rejects rs := by
  intro rejects rs order bs deps pi legal v distinct no laws
  have fail : ∃ i j : Fin n, i<j ∧
      v (perm order i)+v (perm order (finRotate n i)) =
      v (perm order j)+v (perm order (finRotate n j)) := by
    by_contra! good
    apply no
    refine ⟨perm order,pi,?_⟩
    intro i j eq
    rcases lt_trichotomy i j with h|h|h
    · exact (good i j h eq).elim
    · exact h
    · exact (good j i h eq.symm).elim
  obtain ⟨i,j,lt,col⟩ := fail
  let info := bs[j.val*(j.val-1)/2+i.val]!
  let z := info.1
  obtain ⟨hz,step⟩ := legal i j lt
  change ∀ q, row z q=_ at hz
  have zero : (∑ q, row z q • v q)=0 := by
    simp only [hz,sub_smul,add_smul,Finset.sum_sub_distrib,Finset.sum_add_distrib,coordinate,one_smul]
    linear_combination (norm := abel) col
  have current (a : ℕ) (ha : a∈z::rs) : (∑ q, row a q • v q)=0 := by
    rcases List.mem_cons.mp ha with h|h
    · exact h ▸ zero
    · exact laws a h
  cases h : info.2 with
  | inl c =>
    change info.2.elim _ _ = true at step
    simp only [h,Sum.elim_inl,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.any_eq_true] at step
    obtain ⟨limit,inj,refs⟩ := step
    apply (deps[c.1]'limit).property (v ∘ perm c.2) (distinct.comp inj) (relabel v no _ inj)
    intro a ha
    have mem : a ∈ (deps.map Subtype.val)[c.1]! := by simpa [List.getElem!_eq_getElem?_getD,limit] using ha
    obtain ⟨b,hb,same⟩ := refs a mem
    exact relabel_row v _ _ _ inj (current b hb) same
  | inr c =>
    change info.2.elim _ _ = true at step
    simp only [h,Sum.elim_inr,decide_eq_true_eq] at step
    obtain ⟨ne,cert⟩ := step
    change ∀ q : Fin n, (((z::rs).zip c.2.2).map (fun a => a.2*row a.1 q)).sum = _ at cert
    have zero := weighted_rows v row ((z::rs).zip c.2.2) (fun a ha => current a.1 (List.of_mem_zip ha).1)
    simp_rw [cert,sub_smul] at zero
    rw [Finset.sum_sub_distrib,coordinate,coordinate,sub_eq_zero] at zero
    exact ne (distinct (cancel zero))

end CircularSums

namespace CircularSums

private theorem possible_3 {X : Type} [AddCommGroup X] (v : Fin 3 → X) (distinct : Function.Injective v)
    (no : ¬ ∃ f : Fin 3 → Fin 3, Function.Injective f ∧ Function.Injective (fun i => v (f i)+v (f (finRotate 3 i))))
    (p : Fin 3 → Fin 3) (pi : Function.Injective p) :
    False := by
  apply no
  refine ⟨p,pi,?_⟩
  intro i j eq
  fin_cases i <;> fin_cases j
  · rfl
  · exact False.elim ((show (0:Fin 3) ≠ 2 by decide) (pi (distinct (by
      change v (p 0)+v (p 1)=v (p 1)+v (p 2) at eq
      linear_combination (norm := abel) eq))))
  · exact False.elim ((show (1:Fin 3) ≠ 2 by decide) (pi (distinct (by
      change v (p 0)+v (p 1)=v (p 2)+v (p 0) at eq
      linear_combination (norm := abel) eq))))
  · exact False.elim ((show (2:Fin 3) ≠ 0 by decide) (pi (distinct (by
      change v (p 1)+v (p 2)=v (p 0)+v (p 1) at eq
      linear_combination (norm := abel) eq))))
  · rfl
  · exact False.elim ((show (1:Fin 3) ≠ 0 by decide) (pi (distinct (by
      change v (p 1)+v (p 2)=v (p 2)+v (p 0) at eq
      linear_combination (norm := abel) eq))))
  · exact False.elim ((show (2:Fin 3) ≠ 1 by decide) (pi (distinct (by
      change v (p 2)+v (p 0)=v (p 0)+v (p 1) at eq
      linear_combination (norm := abel) eq))))
  · exact False.elim ((show (0:Fin 3) ≠ 1 by decide) (pi (distinct (by
      change v (p 2)+v (p 0)=v (p 1)+v (p 2) at eq
      linear_combination (norm := abel) eq))))
  · rfl

section
variable {X : Type} [AddCommGroup X] (v : Fin 3 → X) (distinct : Function.Injective v)
  (cancel : Function.Injective (fun x : X => (8:ℤ) • x)) (no : ¬ ∃ f : Fin 3 → Fin 3, Function.Injective f ∧ Function.Injective (fun i => v (f i)+v (f (finRotate 3 i))))
include distinct cancel no

end

theorem order_3 {X : Type} [AddCommGroup X] (v : Fin 3 → X) (distinct : Function.Injective v)
    (cancel : Function.Injective (fun x : X => (8:ℤ) • x)) : ∃ f : Fin 3 → Fin 3, Function.Injective f ∧ Function.Injective (fun i => v (f i)+v (f (finRotate 3 i))) := by
  by_contra no
  exact possible_3 v distinct no id Function.injective_id

end CircularSums

namespace CircularSums
section
variable (R : List ℕ → Prop)
variable (step :
    let row (r : ℕ) (q : Fin 4) : ℤ :=
      (if q.val=r%8 then 1 else 0)+(if q.val=r/8%8 then 1 else 0)-
      (if q.val=r/64%8 then 1 else 0)-(if q.val=r/512 then 1 else 0)
    let perm (p : ℕ) (i : Fin 4) : Fin 4 := Fin.ofNat 4 (p/8^i.val%8)
    ∀ (rs : List ℕ) (order : ℕ)
      (bs : Array (ℕ × ((ℕ × ℕ) ⊕ (Fin 4 × Fin 4 × List ℤ))))
      (deps : List {d : List ℕ // R d}),
      Function.Injective (perm order) →
      (∀ i j : Fin 4, i<j →
        let info := bs[j.val*(j.val-1)/2+i.val]!
        let z := info.1
        (∀ q, row z q=(if q=perm order i then 1 else 0)+(if q=perm order (finRotate 4 i) then 1 else 0)-
          (if q=perm order j then 1 else 0)-(if q=perm order (finRotate 4 j) then 1 else 0)) ∧
        info.2.elim
          (fun c => decide (c.1<deps.length) && (decide (Function.Injective (perm c.2)) &&
            ((deps.map Subtype.val)[c.1]!).all (fun a => (z::rs).any (fun b => decide
              ((∀ q, row a q=row b (perm c.2 q)) ∨ (∀ q, row a q= -row b (perm c.2 q)))))))
          (fun c => decide (c.1≠c.2.1 ∧ ∀ q : Fin 4,
            (((z::rs).zip c.2.2).map (fun a => a.2*row a.1 q)).sum =
              (if q=c.1 then 8 else 0)-(if q=c.2.1 then 8 else 0)))=true) →
      R rs)
include step

private theorem exclude4_0 : R [1672] := by
  exact step [1672] 1616
    #[(656,.inr (0,1,[8])),(1616,.inr (0,3,[4,4])),(1610,.inr (2,3,[8])),(208,.inr (2,3,[8])),(202,.inr (0,2,[-4,4])),(217,.inr (1,0,[8]))]
    []
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude4_1 : R [] := by
  exact step [] 1672
    #[(1096,.inr (0,2,[8])),(1672,.inl (0,1672)),(1681,.inr (1,3,[8])),(200,.inr (1,3,[8])),(209,.inl (0,1112)),(218,.inr (2,0,[8]))]
    [⟨_,exclude4_0 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

end

theorem certified_4 {X : Type} [AddCommGroup X] (v : Fin 4 → X) (distinct : Function.Injective v)
    (cancel : Function.Injective (fun x : X => (8:ℤ) • x)) :
    ∃ f : Fin 4 → Fin 4, Function.Injective f ∧ Function.Injective
      (fun i => v (f i)+v (f (finRotate 4 i))) := by
  let row (r : ℕ) (q : Fin 4) : ℤ :=
      (if q.val=r%8 then 1 else 0)+(if q.val=r/8%8 then 1 else 0)-
      (if q.val=r/64%8 then 1 else 0)-(if q.val=r/512 then 1 else 0)
  let perm (p : ℕ) (i : Fin 4) : Fin 4 := Fin.ofNat 4 (p/8^i.val%8)
  let R (rs : List ℕ) := ∀ v : Fin 4 → X, Function.Injective v →
    (¬ ∃ f : Fin 4 → Fin 4, Function.Injective f ∧ Function.Injective
      (fun i => v (f i)+v (f (finRotate 4 i)))) →
    (∀ a∈rs, (∑ q, row a q • v q)=0) → False
  by_contra no
  exact (exclude4_1 R (checked_node cancel row perm)) v distinct no (by simp)

end CircularSums

namespace CircularSums
section
variable (R : List ℕ → Prop)
variable (step :
    let row (r : ℕ) (q : Fin 5) : ℤ :=
      (if q.val=r%8 then 1 else 0)+(if q.val=r/8%8 then 1 else 0)-
      (if q.val=r/64%8 then 1 else 0)-(if q.val=r/512 then 1 else 0)
    let perm (p : ℕ) (i : Fin 5) : Fin 5 := Fin.ofNat 5 (p/8^i.val%8)
    ∀ (rs : List ℕ) (order : ℕ)
      (bs : Array (ℕ × ((ℕ × ℕ) ⊕ (Fin 5 × Fin 5 × List ℤ))))
      (deps : List {d : List ℕ // R d}),
      Function.Injective (perm order) →
      (∀ i j : Fin 5, i<j →
        let info := bs[j.val*(j.val-1)/2+i.val]!
        let z := info.1
        (∀ q, row z q=(if q=perm order i then 1 else 0)+(if q=perm order (finRotate 5 i) then 1 else 0)-
          (if q=perm order j then 1 else 0)-(if q=perm order (finRotate 5 j) then 1 else 0)) ∧
        info.2.elim
          (fun c => decide (c.1<deps.length) && (decide (Function.Injective (perm c.2)) &&
            ((deps.map Subtype.val)[c.1]!).all (fun a => (z::rs).any (fun b => decide
              ((∀ q, row a q=row b (perm c.2 q)) ∨ (∀ q, row a q= -row b (perm c.2 q)))))))
          (fun c => decide (c.1≠c.2.1 ∧ ∀ q : Fin 5,
            (((z::rs).zip c.2.2).map (fun a => a.2*row a.1 q)).sum =
              (if q=c.1 then 8 else 0)-(if q=c.2.1 then 8 else 0)))=true) →
      R rs)
include step

private theorem exclude5_0 : R [2257,1672] := by
  exact step [2257,1672] 10440
    #[(1608,.inr (0,3,[8])),(2248,.inr (0,2,[8,-8])),(2265,.inr (1,4,[8])),(1288,.inr (3,4,[8,0,-8])),(1305,.inr (1,4,[4,4])),(1315,.inr (3,2,[8])),(136,.inr (1,2,[8])),(153,.inr (0,3,[-4,0,4])),(163,.inr (0,1,[-8,-8])),(148,.inr (4,0,[8]))]
    []
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude5_1 : R [1672] := by
  exact step [1672] 14472
    #[(1096,.inr (0,2,[8])),(2184,.inr (3,4,[8,-8])),(2193,.inr (1,4,[8])),(1800,.inr (2,4,[8,-8])),(1809,.inl (0,18056)),(1826,.inr (2,3,[8])),(200,.inr (1,3,[8])),(209,.inr (0,2,[-4,4])),(226,.inl (0,17601)),(220,.inr (4,0,[8]))]
    [⟨_,exclude5_0 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude5_2 : R [] := by
  exact step [] 18056
    #[(1096,.inr (0,2,[8])),(1672,.inl (0,18056)),(1681,.inr (1,3,[8])),(2248,.inl (0,10440)),(2257,.inl (0,2257)),(2266,.inr (2,4,[8])),(264,.inr (1,4,[8])),(273,.inl (0,13408)),(282,.inl (0,5792)),(291,.inr (3,0,[8]))]
    [⟨_,exclude5_1 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

end

theorem certified_5 {X : Type} [AddCommGroup X] (v : Fin 5 → X) (distinct : Function.Injective v)
    (cancel : Function.Injective (fun x : X => (8:ℤ) • x)) :
    ∃ f : Fin 5 → Fin 5, Function.Injective f ∧ Function.Injective
      (fun i => v (f i)+v (f (finRotate 5 i))) := by
  let row (r : ℕ) (q : Fin 5) : ℤ :=
      (if q.val=r%8 then 1 else 0)+(if q.val=r/8%8 then 1 else 0)-
      (if q.val=r/64%8 then 1 else 0)-(if q.val=r/512 then 1 else 0)
  let perm (p : ℕ) (i : Fin 5) : Fin 5 := Fin.ofNat 5 (p/8^i.val%8)
  let R (rs : List ℕ) := ∀ v : Fin 5 → X, Function.Injective v →
    (¬ ∃ f : Fin 5 → Fin 5, Function.Injective f ∧ Function.Injective
      (fun i => v (f i)+v (f (finRotate 5 i)))) →
    (∀ a∈rs, (∑ q, row a q • v q)=0) → False
  by_contra no
  exact (exclude5_2 R (checked_node cancel row perm)) v distinct no (by simp)

end CircularSums

namespace CircularSums
section
variable (R : List ℕ → Prop)
variable (step :
    let row (r : ℕ) (q : Fin 6) : ℤ :=
      (if q.val=r%8 then 1 else 0)+(if q.val=r/8%8 then 1 else 0)-
      (if q.val=r/64%8 then 1 else 0)-(if q.val=r/512 then 1 else 0)
    let perm (p : ℕ) (i : Fin 6) : Fin 6 := Fin.ofNat 6 (p/8^i.val%8)
    ∀ (rs : List ℕ) (order : ℕ)
      (bs : Array (ℕ × ((ℕ × ℕ) ⊕ (Fin 6 × Fin 6 × List ℤ))))
      (deps : List {d : List ℕ // R d}),
      Function.Injective (perm order) →
      (∀ i j : Fin 6, i<j →
        let info := bs[j.val*(j.val-1)/2+i.val]!
        let z := info.1
        (∀ q, row z q=(if q=perm order i then 1 else 0)+(if q=perm order (finRotate 6 i) then 1 else 0)-
          (if q=perm order j then 1 else 0)-(if q=perm order (finRotate 6 j) then 1 else 0)) ∧
        info.2.elim
          (fun c => decide (c.1<deps.length) && (decide (Function.Injective (perm c.2)) &&
            ((deps.map Subtype.val)[c.1]!).all (fun a => (z::rs).any (fun b => decide
              ((∀ q, row a q=row b (perm c.2 q)) ∨ (∀ q, row a q= -row b (perm c.2 q)))))))
          (fun c => decide (c.1≠c.2.1 ∧ ∀ q : Fin 6,
            (((z::rs).zip c.2.2).map (fun a => a.2*row a.1 q)).sum =
              (if q=c.1 then 8 else 0)-(if q=c.2.1 then 8 else 0)))=true) →
      R rs)
include step

private theorem exclude6_0 : R [2842,2257,1632,1672,2824] := by
  exact step [2842,2257,1632,1672,2824] 140120
    #[(2776,.inr (0,5,[8])),(856,.inr (0,1,[24,-48,16,-8,-32,24])),(875,.inr (3,1,[8])),(1112,.inr (0,1,[6,-10,4,4,-12,10])),(1131,.inr (4,5,[-8,0,-8])),(1101,.inr (5,2,[8])),(2200,.inr (4,5,[-8,16,-8,0,16,-8])),(2219,.inr (0,1,[4,0,0,8,-4,4])),(2189,.inr (0,1,[6,-18,-2,10,-26,24])),(2193,.inr (1,4,[8])),(280,.inr (3,4,[8])),(299,.inr (0,1,[6,0,-2,10,-2,6])),(269,.inr (0,1,[12,-12,-8,16,-20,24])),(273,.inr (0,1,[-24,0,16,-8,-8])),(290,.inr (2,0,[8]))]
    []
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude6_1 : R [2842,2257,2784,1672,2824] := by
  exact step [2842,2257,2784,1672,2824] 174280
    #[(1608,.inr (0,3,[8])),(2248,.inr (0,1,[20,-12,-12,4,-24,8])),(2265,.inr (1,4,[8])),(1288,.inr (0,1,[40,-8,8,24,-40,-16])),(1305,.inr (0,1,[-20,12,-12,-16,20,4])),(1315,.inr (3,2,[8])),(2696,.inr (0,1,[-20,12,-12,4,20,4])),(2713,.inr (0,1,[-8,8,-8,0,8])),(2723,.inr (0,1,[-10,0,-12,4,-2,6])),(2708,.inr (4,5,[8])),(328,.inr (1,5,[8])),(345,.inl (0,80641)),(355,.inr (0,3,[-4,0,0,4])),(340,.inr (0,1,[-8,0,0,8,-8])),(362,.inr (2,0,[8]))]
    [⟨_,exclude6_0 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude6_2 : R [2842,2257,1672,2824] := by
  exact step [2842,2257,1672,2824] 142024
    #[(1608,.inr (0,3,[8])),(2760,.inr (2,5,[8,0,0,-8])),(2777,.inr (1,5,[8])),(1352,.inr (0,2,[-8,-8,-8,0,16])),(1369,.inr (0,1,[-8,-16,-8,-16,24])),(1387,.inr (3,2,[8])),(2184,.inr (2,5,[-8,0,0,0,8])),(2201,.inr (0,5,[-4,-8,-4,-8,16])),(2219,.inr (2,5,[-4,0,0,-4,4])),(2197,.inr (5,4,[8])),(264,.inr (1,4,[8])),(281,.inl (0,181896)),(299,.inl (1,181896)),(277,.inr (2,5,[-8,0,8,-8])),(290,.inr (2,0,[8]))]
    [⟨_,exclude6_0 R step⟩,⟨_,exclude6_1 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude6_3 : R [2257,1672,2824] := by
  exact step [2257,1672,2824] 152216
    #[(1240,.inr (0,2,[8])),(664,.inr (0,2,[4,0,4])),(659,.inr (3,1,[8])),(2648,.inr (0,3,[8,8,8,-8])),(2643,.inr (0,5,[8,0,8])),(2634,.inr (2,5,[8])),(2392,.inr (0,2,[8,0,8,-8])),(2387,.inl (0,181896)),(2378,.inr (0,2,[-8,0,0,8])),(2409,.inr (1,4,[8])),(280,.inr (3,4,[8])),(275,.inr (0,5,[-8,0,-8,8])),(266,.inr (0,3,[-8,8])),(297,.inr (0,5,[-4,0,0,4])),(293,.inr (5,0,[8]))]
    [⟨_,exclude6_2 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude6_4 : R [2786,2257,1672] := by
  exact step [2786,2257,1672] 177248
    #[(800,.inr (0,1,[8])),(1120,.inr (0,3,[8,0,8])),(1100,.inr (4,2,[8])),(1696,.inr (1,4,[-8,0,0,8])),(1676,.inr (0,2,[-4,0,-4,8])),(1681,.inr (1,3,[8])),(2784,.inr (0,2,[8,-8])),(2764,.inr (0,3,[-8,8,0,8])),(2769,.inr (1,4,[8,-8])),(2778,.inr (2,5,[8])),(352,.inr (4,5,[8])),(332,.inr (0,3,[-4,4,0,4])),(337,.inl (0,22289)),(346,.inr (1,4,[4,-4,4,4])),(363,.inr (3,0,[8]))]
    [⟨_,exclude6_3 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude6_5 : R [2257,2200,1672] := by
  exact step [2257,2200,1672] 169744
    #[(2192,.inr (0,4,[8])),(1808,.inr (0,1,[8,-8])),(1826,.inr (2,3,[8])),(720,.inr (0,3,[4,0,0,4])),(738,.inr (0,1,[8,0,8])),(732,.inr (4,1,[8])),(2640,.inl (1,164508)),(2658,.inl (0,168148)),(2652,.inr (2,5,[8,8])),(2635,.inr (3,5,[8])),(336,.inr (2,5,[8])),(354,.inr (3,5,[8,0,8])),(348,.inl (0,164508)),(331,.inl (1,140869)),(361,.inr (1,0,[8]))]
    [⟨_,exclude6_3 R step⟩,⟨_,exclude6_4 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude6_6 : R [2257,2840,1672] := by
  exact step [2257,2840,1672] 84680
    #[(1608,.inr (0,3,[8])),(2760,.inr (2,5,[8,0,0,-8])),(2777,.inr (1,5,[8])),(2376,.inl (0,181896)),(2393,.inl (1,8933)),(2411,.inr (3,4,[8])),(1288,.inr (0,5,[-8,0,8,8])),(1305,.inr (1,4,[4,4])),(1323,.inl (1,22289)),(1317,.inr (5,2,[8])),(136,.inr (1,2,[8])),(153,.inr (0,3,[-4,0,0,4])),(171,.inl (1,41196)),(165,.inr (1,4,[8,8,8])),(148,.inr (4,0,[8]))]
    [⟨_,exclude6_3 R step⟩,⟨_,exclude6_4 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude6_7 : R [2257,1672] := by
  exact step [2257,1672] 120968
    #[(1096,.inr (0,2,[8])),(2184,.inr (3,4,[8,0,-8])),(2193,.inr (1,4,[8])),(2824,.inl (0,181896)),(2833,.inr (3,5,[8,-8])),(2850,.inr (2,5,[8])),(1864,.inr (2,5,[8,0,-8])),(1873,.inr (4,5,[8,-8])),(1890,.inl (1,181896)),(1900,.inr (4,3,[8])),(200,.inr (1,3,[8])),(209,.inr (0,2,[-4,0,4])),(226,.inl (2,181896)),(236,.inl (3,181896)),(221,.inr (5,0,[8]))]
    [⟨_,exclude6_3 R step⟩,⟨_,exclude6_4 R step⟩,⟨_,exclude6_5 R step⟩,⟨_,exclude6_6 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude6_8 : R [2786,1672] := by
  exact step [2786,1672] 146056
    #[(1096,.inr (0,2,[8])),(2696,.inr (3,5,[8,0,-8])),(2705,.inr (1,5,[8])),(1864,.inr (2,5,[8,0,-8])),(1873,.inl (0,153224)),(1898,.inr (2,3,[8])),(2248,.inr (2,4,[8,0,-8])),(2257,.inl (0,22289)),(2282,.inr (2,3,[4,4])),(2269,.inr (5,4,[8])),(264,.inr (1,4,[8])),(273,.inl (0,180307)),(298,.inl (0,47776)),(285,.inr (0,2,[-8,-8])),(291,.inr (3,0,[8]))]
    [⟨_,exclude6_7 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude6_9 : R [2216,1672] := by
  exact step [2216,1672] 120968
    #[(1096,.inr (0,2,[8])),(2184,.inr (1,5,[8,-8])),(2193,.inr (1,4,[8])),(2824,.inl (0,108865)),(2833,.inl (0,103720)),(2850,.inr (2,5,[8])),(1864,.inl (1,104994)),(1873,.inl (0,153224)),(1890,.inl (1,181896)),(1900,.inr (4,3,[8])),(200,.inr (1,3,[8])),(209,.inr (0,2,[-4,0,4])),(226,.inl (0,181441)),(236,.inl (0,45410)),(221,.inr (5,0,[8]))]
    [⟨_,exclude6_7 R step⟩,⟨_,exclude6_8 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude6_10 : R [1672] := by
  exact step [1672] 178312
    #[(1096,.inr (0,2,[8])),(2184,.inr (3,4,[8,-8])),(2193,.inr (1,4,[8])),(1800,.inr (2,4,[8,-8])),(1809,.inl (0,181896)),(1826,.inr (2,3,[8])),(2760,.inr (2,5,[8,-8])),(2769,.inl (0,153224)),(2786,.inl (1,181896)),(2780,.inr (4,5,[8])),(328,.inr (1,5,[8])),(337,.inl (0,151635)),(354,.inl (2,181896)),(348,.inl (2,181448)),(363,.inr (3,0,[8]))]
    [⟨_,exclude6_7 R step⟩,⟨_,exclude6_8 R step⟩,⟨_,exclude6_9 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude6_11 : R [] := by
  exact step [] 181896
    #[(1096,.inr (0,2,[8])),(1672,.inl (0,181896)),(1681,.inr (1,3,[8])),(2248,.inl (0,174280)),(2257,.inl (0,166097)),(2266,.inr (2,4,[8])),(2824,.inl (0,109320)),(2833,.inl (0,101137)),(2842,.inl (0,35610)),(2851,.inr (3,5,[8])),(328,.inr (1,5,[8])),(337,.inl (0,144488)),(346,.inl (0,136872)),(355,.inl (0,71912)),(364,.inr (4,0,[8]))]
    [⟨_,exclude6_10 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

end

theorem certified_6 {X : Type} [AddCommGroup X] (v : Fin 6 → X) (distinct : Function.Injective v)
    (cancel : Function.Injective (fun x : X => (8:ℤ) • x)) :
    ∃ f : Fin 6 → Fin 6, Function.Injective f ∧ Function.Injective
      (fun i => v (f i)+v (f (finRotate 6 i))) := by
  let row (r : ℕ) (q : Fin 6) : ℤ :=
      (if q.val=r%8 then 1 else 0)+(if q.val=r/8%8 then 1 else 0)-
      (if q.val=r/64%8 then 1 else 0)-(if q.val=r/512 then 1 else 0)
  let perm (p : ℕ) (i : Fin 6) : Fin 6 := Fin.ofNat 6 (p/8^i.val%8)
  let R (rs : List ℕ) := ∀ v : Fin 6 → X, Function.Injective v →
    (¬ ∃ f : Fin 6 → Fin 6, Function.Injective f ∧ Function.Injective
      (fun i => v (f i)+v (f (finRotate 6 i)))) →
    (∀ a∈rs, (∑ q, row a q • v q)=0) → False
  by_contra no
  exact (exclude6_11 R (checked_node cancel row perm)) v distinct no (by simp)

end CircularSums

namespace CircularSums
section
variable (R : List ℕ → Prop)
variable (step :
    let row (r : ℕ) (q : Fin 7) : ℤ :=
      (if q.val=r%8 then 1 else 0)+(if q.val=r/8%8 then 1 else 0)-
      (if q.val=r/64%8 then 1 else 0)-(if q.val=r/512 then 1 else 0)
    let perm (p : ℕ) (i : Fin 7) : Fin 7 := Fin.ofNat 7 (p/8^i.val%8)
    ∀ (rs : List ℕ) (order : ℕ)
      (bs : Array (ℕ × ((ℕ × ℕ) ⊕ (Fin 7 × Fin 7 × List ℤ))))
      (deps : List {d : List ℕ // R d}),
      Function.Injective (perm order) →
      (∀ i j : Fin 7, i<j →
        let info := bs[j.val*(j.val-1)/2+i.val]!
        let z := info.1
        (∀ q, row z q=(if q=perm order i then 1 else 0)+(if q=perm order (finRotate 7 i) then 1 else 0)-
          (if q=perm order j then 1 else 0)-(if q=perm order (finRotate 7 j) then 1 else 0)) ∧
        info.2.elim
          (fun c => decide (c.1<deps.length) && (decide (Function.Injective (perm c.2)) &&
            ((deps.map Subtype.val)[c.1]!).all (fun a => (z::rs).any (fun b => decide
              ((∀ q, row a q=row b (perm c.2 q)) ∨ (∀ q, row a q= -row b (perm c.2 q)))))))
          (fun c => decide (c.1≠c.2.1 ∧ ∀ q : Fin 7,
            (((z::rs).zip c.2.2).map (fun a => a.2*row a.1 q)).sum =
              (if q=c.1 then 8 else 0)-(if q=c.2.1 then 8 else 0)))=true) →
      R rs)
include step

private theorem exclude7_0 : R [2866,2721,1672,3336] := by
  exact step [2866,2721,1672,3336] 671048
    #[(2632,.inr (0,5,[8])),(3400,.inr (0,3,[8,0,-8,8,-8])),(3433,.inr (1,6,[8])),(1928,.inr (2,6,[8,0,0,-8])),(1961,.inr (0,2,[-6,-4,-2,6,2])),(1973,.inr (5,3,[8])),(2248,.inr (0,2,[-24,8,-8,24,8])),(2281,.inr (0,1,[-8,0,-8,8])),(2293,.inr (0,6,[-8,0,-8,8])),(2270,.inr (6,4,[8])),(1288,.inr (2,6,[-8,0,0,0,8])),(1321,.inr (0,3,[-4,0,-4,8])),(1333,.inr (2,5,[-4,4])),(1310,.inr (2,6,[-4,0,0,-4,4])),(1315,.inr (3,2,[8])),(136,.inr (1,2,[8])),(169,.inr (0,6,[-4,-4,0,0,4])),(181,.inr (0,3,[-4,0,-4,8,-4])),(158,.inr (2,5,[-4,4,4,-4])),(163,.inr (2,5,[-8,0,8,-8])),(148,.inr (4,0,[8]))]
    []
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude7_1 : R [2721,2864,1672,3336] := by
  exact step [2721,2864,1672,3336] 1688904
    #[(2632,.inr (0,5,[8])),(1352,.inr (0,2,[24,-16,-8,0,-8])),(1385,.inr (1,2,[8])),(2184,.inr (2,6,[-8,0,0,0,8])),(2217,.inr (0,3,[-4,-4,0,8])),(2197,.inr (5,4,[8])),(1800,.inr (0,2,[-12,-4,4,12,4])),(1833,.inr (0,1,[-8,-8,0,8])),(1813,.inr (0,2,[-8,-8,0,8])),(1826,.inr (2,3,[8])),(3272,.inr (2,6,[8,0,0,-8])),(3305,.inr (0,2,[-12,-4,-8,12,4])),(3285,.inr (2,5,[8,8,8,-8])),(3298,.inr (2,6,[4,0,0,-4,4])),(3292,.inr (4,6,[8])),(392,.inr (1,6,[8])),(425,.inr (0,6,[-8,0,-8,0,8])),(405,.inr (0,2,[-12,-4,-8,0,4])),(418,.inr (2,5,[8,0,8])),(412,.inr (0,2,[24,-16,16,24,-8])),(435,.inr (3,0,[8]))]
    []
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude7_2 : R [2721,1672,3336] := by
  exact step [2721,1672,3336] 1661128
    #[(1608,.inr (0,3,[8])),(2248,.inr (1,5,[8,8,-8])),(2265,.inr (1,4,[8])),(2824,.inr (5,6,[-8,0,0,8])),(2841,.inr (4,6,[-8,8,-8,8])),(2851,.inr (3,5,[8])),(1352,.inr (0,4,[8,-8])),(1369,.inr (2,6,[-8,8,-8,8])),(1379,.inr (0,2,[8,-8,8])),(1388,.inr (4,2,[8])),(3208,.inr (1,5,[-8,8,0,8])),(3225,.inr (2,5,[-8,8,-8,8])),(3235,.inr (1,5,[-4,8,-4,4])),(3244,.inl (0,1754760)),(3221,.inr (5,6,[8])),(392,.inr (1,6,[8])),(409,.inr (0,5,[-8,8,-8,8])),(419,.inr (5,6,[8,-8,8])),(428,.inl (1,1754760)),(405,.inr (0,4,[-4,-4,0,4])),(434,.inr (2,0,[8]))]
    [⟨_,exclude7_0 R step⟩,⟨_,exclude7_1 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude7_3 : R [3426,2721,3353,1672] := by
  exact step [3426,2721,3353,1672] 1260168
    #[(1096,.inr (0,2,[8])),(2696,.inr (0,4,[8,0,-8])),(2705,.inr (1,5,[8])),(1864,.inr (2,5,[8,0,0,0,-8])),(1873,.inr (1,4,[4,-4,0,4])),(1898,.inr (2,3,[8])),(3272,.inr (0,3,[-8,8,-8,0,16])),(3281,.inr (0,1,[-8,8,-8,0,8])),(3306,.inl (0,1587285)),(3293,.inr (5,6,[8])),(2440,.inl (0,1754760)),(2449,.inr (0,6,[-8,8,-8,8,8])),(2474,.inr (0,3,[-4,4,-8,0,8])),(2461,.inr (1,5,[-8,0,0,8])),(2483,.inr (3,4,[8])),(264,.inr (1,4,[8])),(273,.inr (0,6,[-4,4,-4,4,4])),(298,.inr (0,1,[-8,0,-8])),(285,.inr (0,3,[-4,0,-4,0,4])),(307,.inr (1,5,[8,8,0,0,8])),(294,.inr (6,0,[8]))]
    [⟨_,exclude7_2 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude7_4 : R [2721,3353,2736,1672] := by
  exact step [2721,3353,2736,1672] 1002120
    #[(1096,.inr (0,2,[8])),(2696,.inr (0,3,[16,-8,-8,-8])),(2705,.inr (1,5,[8])),(2376,.inl (0,736008)),(2385,.inr (1,5,[4,4])),(2410,.inr (2,4,[8])),(3336,.inl (0,1754760)),(3345,.inr (2,3,[8,0,-8])),(3370,.inr (0,3,[16,8,-8,8])),(3365,.inr (5,6,[8])),(1928,.inr (0,5,[8,0,0,8,-8])),(1937,.inl (0,1151381)),(1962,.inl (0,1587285)),(1957,.inl (0,377258)),(1972,.inr (4,3,[8])),(200,.inr (1,3,[8])),(209,.inl (0,1154069)),(234,.inr (1,4,[8,0,8,8])),(229,.inl (0,379946)),(244,.inr (0,1,[-8,0,-8])),(222,.inr (6,0,[8]))]
    [⟨_,exclude7_2 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude7_5 : R [2721,3353,1672] := by
  exact step [2721,3353,1672] 1747144
    #[(1608,.inr (0,3,[8])),(2248,.inr (1,5,[8,8,0,-8])),(2265,.inr (1,4,[8])),(1288,.inr (1,6,[-8,0,8,8])),(1305,.inr (2,6,[-8,0,8])),(1315,.inr (3,2,[8])),(2696,.inr (0,4,[8,-8])),(2713,.inr (1,6,[-8,8,8])),(2723,.inr (0,2,[8,-8,0,8])),(2708,.inr (4,5,[8])),(3400,.inl (0,670600)),(3417,.inr (0,3,[8,-8,-8,8])),(3427,.inr (0,6,[8,-8,0,8])),(3412,.inl (1,1754760)),(3434,.inr (2,6,[8])),(392,.inr (1,6,[8])),(409,.inr (0,4,[-8,0,8])),(419,.inr (5,6,[8,-8,0,8])),(404,.inr (1,6,[4,0,4,4])),(426,.inl (2,1754760)),(437,.inr (5,0,[8]))]
    [⟨_,exclude7_2 R step⟩,⟨_,exclude7_3 R step⟩,⟨_,exclude7_4 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude7_6 : R [2721,2201,1672] := by
  exact step [2721,2201,1672] 1743056
    #[(1680,.inr (0,3,[8])),(2256,.inr (2,5,[8,8,0,-8])),(2266,.inr (2,4,[8])),(784,.inr (0,5,[8,8])),(794,.inr (0,3,[4,0,-4,8])),(803,.inr (3,1,[8])),(2640,.inr (0,3,[2,-2,-2,6])),(2650,.inr (0,5,[8,0,0,8])),(2659,.inr (0,1,[8,-8,0,8])),(2636,.inr (4,5,[8])),(3408,.inl (1,1724499)),(3418,.inl (0,1724499)),(3427,.inr (0,6,[8,-8,0,8])),(3404,.inr (2,6,[8,-8])),(3433,.inr (1,6,[8])),(400,.inr (2,6,[8])),(410,.inr (1,6,[8,0,0,8])),(419,.inr (5,6,[8,-8,0,8])),(396,.inl (0,1673868)),(425,.inl (1,1673868)),(437,.inr (5,0,[8]))]
    [⟨_,exclude7_2 R step⟩,⟨_,exclude7_5 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude7_7 : R [2721,1672] := by
  exact step [2721,1672] 1395912
    #[(1608,.inr (0,3,[8])),(3272,.inr (2,6,[8,0,-8])),(3289,.inr (1,6,[8])),(2440,.inl (0,1754760)),(2457,.inl (1,1754760)),(2483,.inr (3,4,[8])),(1288,.inr (3,4,[8,0,-8])),(1305,.inl (2,1754760)),(1331,.inl (1,1587285)),(1318,.inr (6,2,[8])),(2696,.inr (0,4,[8,-8])),(2713,.inr (3,4,[8,-8])),(2739,.inl (0,1587285)),(2726,.inr (1,6,[-8,8])),(2708,.inr (4,5,[8])),(328,.inr (1,5,[8])),(345,.inr (1,4,[8,-8,8])),(371,.inr (4,6,[-8,8,-8])),(358,.inr (3,6,[-8,8,-8])),(340,.inr (2,3,[8,-8,8])),(362,.inr (2,0,[8]))]
    [⟨_,exclude7_2 R step⟩,⟨_,exclude7_5 R step⟩,⟨_,exclude7_6 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude7_8 : R [2160,3280,1672] := by
  exact step [2160,3280,1672] 1751176
    #[(1096,.inr (0,2,[8])),(2184,.inr (3,4,[8,0,0,-8])),(2193,.inr (1,4,[8])),(1800,.inl (0,1517761)),(1809,.inl (0,1449168)),(1826,.inr (2,3,[8])),(2760,.inl (0,1256129)),(2769,.inl (0,1219792)),(2786,.inl (0,445648)),(2780,.inr (4,5,[8])),(3400,.inl (0,1158017)),(3409,.inl (0,874608)),(3426,.inl (0,873264)),(3420,.inl (0,643888)),(3435,.inr (3,6,[8])),(392,.inr (1,6,[8])),(401,.inr (2,4,[8,8])),(418,.inl (0,1468033)),(412,.inl (0,1467585)),(427,.inl (0,1238209)),(437,.inr (5,0,[8]))]
    [⟨_,exclude7_7 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude7_9 : R [2160,1672] := by
  exact step [2160,1672] 1361808
    #[(3216,.inr (0,6,[8])),(1936,.inl (1,1754760)),(1970,.inr (2,3,[8])),(2256,.inl (0,1391649)),(2290,.inl (0,1418032)),(2270,.inr (6,4,[8])),(784,.inr (2,6,[8,-8])),(818,.inl (0,1525384)),(798,.inl (0,1524936)),(803,.inr (3,1,[8])),(2640,.inl (0,944706)),(2674,.inl (0,960624)),(2654,.inl (0,702576)),(2659,.inl (0,1725640)),(2636,.inr (4,5,[8])),(336,.inr (2,5,[8])),(370,.inl (0,1267329)),(350,.inl (0,1266881)),(355,.inl (0,703521)),(332,.inr (5,6,[-8,-8])),(361,.inr (1,0,[8]))]
    [⟨_,exclude7_7 R step⟩,⟨_,exclude7_8 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude7_10 : R [1672] := by
  exact step [1672] 1692936
    #[(2120,.inr (0,4,[8])),(1288,.inr (3,4,[8,-8])),(1313,.inr (1,2,[8])),(2696,.inr (3,5,[8,-8])),(2721,.inl (0,1754760)),(2708,.inr (4,5,[8])),(1864,.inr (2,5,[8,-8])),(1889,.inl (0,1754312)),(1876,.inl (1,1266202)),(1898,.inr (2,3,[8])),(3272,.inr (2,6,[8,-8])),(3297,.inl (0,1524936)),(3284,.inl (1,1237530)),(3306,.inl (1,1466906)),(3293,.inr (5,6,[8])),(392,.inr (1,6,[8])),(417,.inl (1,1754760)),(404,.inl (0,1468033)),(426,.inl (0,1238657)),(413,.inl (0,1238209)),(435,.inr (3,0,[8]))]
    [⟨_,exclude7_7 R step⟩,⟨_,exclude7_9 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude7_11 : R [] := by
  exact step [] 1754760
    #[(1096,.inr (0,2,[8])),(1672,.inl (0,1754760)),(1681,.inr (1,3,[8])),(2248,.inl (0,1747144)),(2257,.inl (0,1738961)),(2266,.inr (2,4,[8])),(2824,.inl (0,1682184)),(2833,.inl (0,1674001)),(2842,.inl (0,1608474)),(2851,.inr (3,5,[8])),(3400,.inl (0,1158472)),(3409,.inl (0,1150289)),(3418,.inl (0,1084762)),(3427,.inl (0,560483)),(3436,.inr (4,6,[8])),(392,.inr (1,6,[8])),(401,.inl (0,1455216)),(410,.inl (0,1447600)),(419,.inl (0,1382640)),(428,.inl (0,858928)),(437,.inr (5,0,[8]))]
    [⟨_,exclude7_10 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

end

theorem certified_7 {X : Type} [AddCommGroup X] (v : Fin 7 → X) (distinct : Function.Injective v)
    (cancel : Function.Injective (fun x : X => (8:ℤ) • x)) :
    ∃ f : Fin 7 → Fin 7, Function.Injective f ∧ Function.Injective
      (fun i => v (f i)+v (f (finRotate 7 i))) := by
  let row (r : ℕ) (q : Fin 7) : ℤ :=
      (if q.val=r%8 then 1 else 0)+(if q.val=r/8%8 then 1 else 0)-
      (if q.val=r/64%8 then 1 else 0)-(if q.val=r/512 then 1 else 0)
  let perm (p : ℕ) (i : Fin 7) : Fin 7 := Fin.ofNat 7 (p/8^i.val%8)
  let R (rs : List ℕ) := ∀ v : Fin 7 → X, Function.Injective v →
    (¬ ∃ f : Fin 7 → Fin 7, Function.Injective f ∧ Function.Injective
      (fun i => v (f i)+v (f (finRotate 7 i)))) →
    (∀ a∈rs, (∑ q, row a q • v q)=0) → False
  by_contra no
  exact (exclude7_11 R (checked_node cancel row perm)) v distinct no (by simp)

end CircularSums

namespace CircularSums
section
variable (R : List ℕ → Prop)
variable (step :
    let row (r : ℕ) (q : Fin 8) : ℤ :=
      (if q.val=r%8 then 1 else 0)+(if q.val=r/8%8 then 1 else 0)-
      (if q.val=r/64%8 then 1 else 0)-(if q.val=r/512 then 1 else 0)
    let perm (p : ℕ) (i : Fin 8) : Fin 8 := Fin.ofNat 8 (p/8^i.val%8)
    ∀ (rs : List ℕ) (order : ℕ)
      (bs : Array (ℕ × ((ℕ × ℕ) ⊕ (Fin 8 × Fin 8 × List ℤ))))
      (deps : List {d : List ℕ // R d}),
      Function.Injective (perm order) →
      (∀ i j : Fin 8, i<j →
        let info := bs[j.val*(j.val-1)/2+i.val]!
        let z := info.1
        (∀ q, row z q=(if q=perm order i then 1 else 0)+(if q=perm order (finRotate 8 i) then 1 else 0)-
          (if q=perm order j then 1 else 0)-(if q=perm order (finRotate 8 j) then 1 else 0)) ∧
        info.2.elim
          (fun c => decide (c.1<deps.length) && (decide (Function.Injective (perm c.2)) &&
            ((deps.map Subtype.val)[c.1]!).all (fun a => (z::rs).any (fun b => decide
              ((∀ q, row a q=row b (perm c.2 q)) ∨ (∀ q, row a q= -row b (perm c.2 q)))))))
          (fun c => decide (c.1≠c.2.1 ∧ ∀ q : Fin 8,
            (((z::rs).zip c.2.2).map (fun a => a.2*row a.1 q)).sum =
              (if q=c.1 then 8 else 0)-(if q=c.2.1 then 8 else 0)))=true) →
      R rs)
include step

private theorem exclude8_0 : R [2257,3176,2128,3320,1672,3976] := by
  exact step [2257,3176,2128,3320,1672,3976] 11521160
    #[(1096,.inr (0,2,[8])),(3208,.inr (2,7,[-8,0,0,0,0,0,8])),(3217,.inr (1,6,[8])),(2440,.inr (4,7,[-8,0,0,0,0,0,8])),(2449,.inr (2,7,[-8,8,0,0,0,-8,8])),(2482,.inr (2,4,[8])),(3848,.inr (0,7,[-8,0,0,8,-8,8,8])),(3857,.inr (0,1,[-16,8,0,8,-8,0,8])),(3890,.inr (0,1,[8,-8,0,0,8])),(3878,.inr (6,7,[8])),(1992,.inr (2,7,[8,0,0,0,0,-8])),(2001,.inr (4,7,[8,-8])),(2034,.inr (2,7,[4,0,0,0,0,-4,4])),(2022,.inr (0,7,[2,-2,0,4,-2,2,4])),(2044,.inr (4,3,[8])),(2760,.inr (0,7,[8,0,8,0,-8])),(2769,.inr (2,7,[8,0,8,0,-8])),(2802,.inr (0,1,[2,-4,2,4,0,2])),(2790,.inr (2,7,[4,4,4,0,-4,-4,4])),(2812,.inr (0,7,[4,0,4,4,-8,4,4])),(2783,.inr (7,5,[8])),(328,.inr (1,5,[8])),(337,.inr (0,1,[16,-8,16,8,-8,16,-8])),(370,.inr (0,1,[4,-4,4,4,0,4])),(358,.inr (0,7,[4,0,4,4,-4,4,4])),(380,.inr (0,1,[8,0,8,8,-8,8])),(351,.inr (0,7,[-4,-4,-4,4,0,0,4])),(363,.inr (3,0,[8]))]
    []
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_1 : R [2257,3176,2128,1672,3976] := by
  exact step [2257,3176,2128,1672,3976] 16082696
    #[(2120,.inr (0,4,[8])),(1800,.inr (0,1,[-8,0,0,8,8])),(1825,.inr (1,3,[8])),(3272,.inr (0,5,[8,-8,-8,8])),(3297,.inr (4,5,[8,-8,-8,8])),(3292,.inr (4,6,[8])),(1416,.inr (2,7,[-8,0,0,0,0,8])),(1441,.inr (0,6,[8,0,0,8])),(1436,.inr (0,7,[-8,-8,0,0,0,8])),(1459,.inr (3,2,[8])),(2696,.inr (0,7,[-8,-8,-8,8,8,8])),(2721,.inr (0,5,[8,0,0,8])),(2716,.inr (0,6,[8,8,8])),(2739,.inr (0,1,[-4,-8,-4,8,4])),(2710,.inr (6,5,[8])),(3912,.inr (0,1,[8,0,8,0,0,-8])),(3937,.inr (1,4,[-8,0,-8,0,0,8])),(3932,.inr (0,1,[4,0,4,4,4,-4])),(3955,.inr (0,6,[-8,-8,-8,8,0,8])),(3926,.inr (4,7,[8,0,8,-8])),(3946,.inr (2,7,[8])),(456,.inr (1,7,[8])),(481,.inr (2,7,[8,0,0,8])),(476,.inr (0,7,[8,0,0,8,8])),(499,.inl (0,16434824)),(470,.inr (0,7,[4,-4,0,4,4,4])),(490,.inr (6,7,[8,-8,-8,8,8])),(509,.inr (5,0,[8]))]
    [⟨_,exclude8_0 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_2 : R [3176,2128,3928,1672,3976] := by
  exact step [3176,2128,3928,1672,3976] 13524616
    #[(1096,.inr (0,2,[8])),(3720,.inr (0,5,[-8,0,0,8,8])),(3729,.inr (1,7,[8])),(3016,.inr (0,1,[8,8,0,0,0,-8])),(3025,.inr (0,1,[4,8,0,4,4,-8])),(3066,.inr (2,5,[8])),(2376,.inr (2,7,[-8,-8,8,0,0,8])),(2385,.inr (0,7,[-8,-8,8,0,0,8])),(2426,.inr (6,7,[-8,-8,8])),(2415,.inr (7,4,[8])),(1800,.inr (0,1,[-8,0,8,0,8])),(1809,.inl (0,16434824)),(1850,.inr (0,6,[8,8,-8,8])),(1839,.inr (0,1,[-4,4,4,0,4,-4])),(1829,.inr (5,3,[8])),(3272,.inr (0,5,[8,0,0,8,0,-8])),(3281,.inr (2,5,[8,0,0,8,0,-8])),(3322,.inr (0,5,[4,0,0,8,4,-4])),(3311,.inr (0,6,[8,0,0,8])),(3301,.inr (1,4,[-8,0,0,-8,0,8])),(3292,.inr (4,6,[8])),(392,.inr (1,6,[8])),(401,.inr (0,6,[8,8,0,8,8,-8])),(442,.inr (0,6,[4,4,0,4,4])),(431,.inl (0,6971265)),(421,.inr (0,1,[8,0,8,8,8,-8])),(412,.inr (0,6,[8,0,8,0,8])),(435,.inr (3,0,[8]))]
    [⟨_,exclude8_1 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_3 : R [3176,2128,2840,1672,3976] := by
  exact step [3176,2128,2840,1672,3976] 16070768
    #[(944,.inr (0,1,[8])),(2160,.inr (2,6,[-8,0,8])),(2126,.inr (6,4,[8])),(1840,.inr (0,6,[-8,0,8,0,8])),(1806,.inr (0,3,[-4,-4,8,-4,8])),(1825,.inr (1,3,[8])),(1264,.inr (0,2,[4,4,-4,4])),(1230,.inr (0,6,[-8,0,0,0,8])),(1249,.inr (0,3,[8,0,8])),(1244,.inr (4,2,[8])),(2736,.inr (4,7,[8,0,0,-8,-8,8])),(2702,.inr (0,2,[8,8])),(2721,.inr (0,3,[4,0,8,-4,4])),(2716,.inr (1,4,[-8,0,-8,8])),(2707,.inr (3,5,[8])),(3952,.inl (0,6971265)),(3918,.inr (0,2,[4,8,-4,4,4,-4])),(3937,.inr (1,4,[-8,-8,0,0,0,8])),(3932,.inr (0,1,[4,4,4,0,4,-4])),(3923,.inr (0,1,[8,8,0,0,8,-8])),(3946,.inr (2,7,[8])),(496,.inr (6,7,[8])),(462,.inr (0,6,[-4,0,0,0,0,4])),(481,.inr (0,2,[8,8,0,8,8,-8])),(476,.inr (0,2,[4,4,0,4,8,-4])),(467,.inr (0,6,[-8,0,0,0,-8,8])),(490,.inr (2,5,[-8,-8,8,-8,-8,8])),(509,.inr (5,0,[8]))]
    [⟨_,exclude8_1 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_4 : R [3176,2128,1672,3976] := by
  exact step [3176,2128,1672,3976] 7535696
    #[(656,.inr (0,1,[8])),(3152,.inr (2,5,[8,-8])),(3146,.inr (2,6,[8])),(3984,.inr (0,3,[8,0,0,8,-8])),(3978,.inr (0,2,[-8,0,0,0,8])),(4017,.inr (1,7,[8])),(3024,.inr (1,4,[-8,-8,8,0,8])),(3018,.inr (0,3,[8,8,0,8,-8])),(3057,.inr (0,7,[8,8])),(3070,.inr (6,5,[8])),(2384,.inr (0,6,[8,8,-8])),(2378,.inr (0,7,[-8,-8,8,0,8])),(2417,.inr (0,3,[-8,-8,8,8])),(2430,.inr (2,7,[-8,-8,8])),(2415,.inr (7,4,[8])),(1808,.inr (0,2,[-8,0,8,8])),(1802,.inl (0,16434824)),(1841,.inr (0,5,[-8,-8,8,8])),(1854,.inr (0,1,[-8,0,8,8,-8])),(1839,.inr (0,1,[-4,4,4,4,-4])),(1829,.inr (5,3,[8])),(208,.inr (2,3,[8])),(202,.inr (0,2,[-4,0,0,4])),(241,.inr (3,5,[-8,-8])),(254,.inr (0,2,[-8,0,0,8,-8])),(239,.inl (1,16434824)),(229,.inl (2,16434824)),(220,.inr (4,0,[8]))]
    [⟨_,exclude8_1 R step⟩,⟨_,exclude8_2 R step⟩,⟨_,exclude8_3 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_5 : R [2282,3994,3345,2128,3920,1672,3976] := by
  exact step [2282,3994,3345,2128,3920,1672,3976] 13359304
    #[(1608,.inr (0,3,[8])),(2248,.inr (0,1,[-8,0,0,0,8,0,8])),(2265,.inr (1,4,[8])),(2824,.inr (0,1,[-4,-4,-4,0,8,0,0,4])),(2841,.inr (4,6,[-8,-8,0,8])),(2851,.inr (3,5,[8])),(3912,.inr (0,3,[-8,0,0,0,0,8,8])),(3929,.inr (0,3,[-4,0,-4,0,0,4,0,4])),(3939,.inr (0,1,[-16,-8,8,-8,0,8])),(3948,.inr (4,7,[8])),(1480,.inr (1,4,[8,0,-16,8,0,0,-16,8])),(1497,.inr (0,1,[-2,-2,2,-4,6,-2,2,2])),(1507,.inr (0,3,[-8,0,0,-8,0,0,0,8])),(1516,.inr (0,1,[-16,8,24,-24,0,-8,16])),(1533,.inr (5,2,[8])),(3208,.inr (0,1,[16,8,0,-8,0,8,-8,-8])),(3225,.inr (0,1,[-8,-8,8,0,8,-8,8])),(3235,.inr (0,3,[8,8,-8,0,0,8])),(3244,.inr (1,4,[-8,0,0,0,0,-8,0,8])),(3261,.inr (0,1,[4,0,-4,-4,4,4,-4,4])),(3223,.inr (7,6,[8])),(392,.inr (1,6,[8])),(409,.inr (0,1,[-16,-8,8,8,0,-8])),(419,.inr (0,1,[4,0,8,-4,8,0,12,-8])),(428,.inr (0,3,[4,0,0,0,4,4,8,-4])),(445,.inr (1,4,[-8,0,8,8,0,-8,8,-8])),(407,.inl (0,12531792)),(434,.inr (2,0,[8]))]
    [⟨_,exclude8_4 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_6 : R [2282,3994,2128,3920,1672,3976] := by
  exact step [2282,3994,2128,3920,1672,3976] 16108680
    #[(1096,.inr (0,2,[8])),(3208,.inr (0,2,[-8,-8,24,8,-8,32,-16])),(3217,.inr (1,6,[8])),(2440,.inr (1,5,[8,0,-8,-8,8,-8])),(2449,.inl (0,16434824)),(2482,.inr (2,4,[8])),(1800,.inr (0,1,[-8,0,16,8,0,24,-16])),(1809,.inr (1,5,[8,-8,-48,0,0,-48,48])),(1842,.inr (0,3,[-8,8,8,0,8,16,-16])),(1830,.inr (6,3,[8])),(2760,.inr (0,2,[-4,-4,0,4,0,8])),(2769,.inr (5,7,[-8,8,-8,-8,8,-8,8])),(2802,.inr (0,2,[-8,0,0,0,8,8,-8])),(2790,.inr (0,3,[8,0,8,8,-8,8])),(2780,.inr (4,5,[8])),(3912,.inr (0,3,[-8,0,0,0,8,8])),(3921,.inr (0,1,[-8,0,0,0,8])),(3954,.inr (0,6,[-8,0,0,0,8])),(3942,.inr (0,2,[4,-4,36,8,-8,40,-32])),(3932,.inr (0,2,[8,0,8,8,-8,16,-8])),(3947,.inr (3,7,[8])),(456,.inr (1,7,[8])),(465,.inr (0,3,[-8,8,8,-8,8,8,-8])),(498,.inr (2,6,[-8,8,-8,-8,8,-16,8])),(486,.inr (5,7,[8,0,0,8,-8,0,8])),(476,.inr (0,2,[4,-4,4,8,-4,12,-4])),(491,.inr (6,7,[8,0,0,0,8,8,-8])),(509,.inr (5,0,[8]))]
    [⟨_,exclude8_5 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_7 : R [2282,3994,2289,2128,3448,1672,3976] := by
  exact step [2282,3994,2289,2128,3448,1672,3976] 15383816
    #[(2120,.inr (0,4,[8])),(3336,.inr (0,2,[4,-4,4,-4,4,-4,12,-8])),(3361,.inr (1,6,[8])),(1928,.inr (0,1,[4,-4,0,-4,8,-4,4,-4])),(1953,.inr (0,2,[-4,0,8,-4,0,0,16,-8])),(1972,.inr (4,3,[8])),(2760,.inr (0,2,[-4,-4,4,0,4,0,12,-4])),(2785,.inr (1,4,[-4,0,-24,8,-4,4,-28,28])),(2804,.inr (0,2,[-2,-4,0,-2,4,-2,8,-2])),(2782,.inr (6,5,[8])),(1352,.inr (0,1,[-8,-8,0,0,8,0,8])),(1377,.inr (0,2,[-8,-8,-8,0,0,0,0,8])),(1396,.inr (1,4,[-8,-8,0,8])),(1374,.inr (0,2,[8,8,8,-8,0,0,16,-8])),(1387,.inr (3,2,[8])),(3720,.inr (0,1,[-4,-4,4,-4,8,-4,12,-4])),(3745,.inr (0,1,[4,0,0,-4,8,0,4,-4])),(3764,.inr (0,1,[2,0,0,-4,6,0,4,-2])),(3742,.inr (0,1,[-2,-4,0,-4,8,-4,6,-2])),(3755,.inr (0,1,[-1,-2,1,-5,7,-3,7,-3])),(3733,.inr (5,7,[8])),(456,.inr (1,7,[8])),(481,.inr (1,4,[-8,0,0,8,-8,0,-8,8])),(500,.inr (2,3,[8,8,0,0,0,8])),(478,.inr (0,1,[-8,-8,0,0,8,-8])),(491,.inr (1,4,[8,0,0,8,0,8])),(469,.inr (0,1,[4,-4,0,-4,8,0,8,-4])),(506,.inr (2,0,[8]))]
    []
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_8 : R [2282,3994,2289,2128,1672,3976] := by
  exact step [2282,3994,2289,2128,1672,3976] 16434768
    #[(656,.inr (0,1,[8])),(1616,.inr (0,3,[4,0,0,0,0,4])),(1610,.inr (2,3,[8])),(2256,.inr (0,2,[-8,0,0,0,8,8])),(2250,.inr (1,5,[8,-8])),(2265,.inr (1,4,[8])),(2832,.inr (1,5,[8,0,-16,0,-8,-16,16])),(2826,.inr (5,7,[-8,0,0,8,0,-8,8])),(2841,.inr (4,7,[-8,-8,8,8])),(2851,.inr (3,5,[8])),(3408,.inl (0,14599816)),(3402,.inr (1,5,[4,-4,4,4,0,4,-4])),(3417,.inr (6,7,[-8,-8,8,8])),(3427,.inr (1,5,[8,0,-8,8,0,-8,8])),(3436,.inr (4,6,[8])),(3984,.inr (0,3,[8,0,0,0,0,8,-8])),(3978,.inr (0,2,[-8,0,0,0,0,0,8])),(3993,.inr (0,3,[-8,0,0,0,0,0,8])),(4003,.inr (0,1,[8,0,-8,0,8])),(4012,.inr (0,1,[4,-4,0,0,8,4,-4])),(4021,.inr (5,7,[8])),(464,.inr (2,7,[8])),(458,.inr (0,3,[8,0,0,-8,8,16,-8])),(473,.inr (0,2,[8,0,-8,-8,8,8])),(483,.inr (0,1,[4,0,0,-4,8,8,-4])),(492,.inr (6,7,[8,-8,8,8,8,8,-8])),(501,.inl (1,16434824)),(510,.inr (6,0,[8]))]
    [⟨_,exclude8_6 R step⟩,⟨_,exclude8_7 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_9 : R [2282,3994,3369,2128,1672,3976] := by
  exact step [2282,3994,3369,2128,1672,3976] 13254248
    #[(872,.inr (0,1,[8])),(3688,.inl (0,14599816)),(3661,.inr (5,7,[8])),(2024,.inr (0,2,[4,-8,0,4,4,4,-4])),(1997,.inr (0,7,[8,-8,-8,0,8,-8,8])),(2041,.inr (1,3,[8])),(2280,.inr (0,2,[8,-8,8,0,0,8,-8])),(2253,.inr (0,3,[-8,8,-8,0,0,0,8])),(2297,.inl (1,14599816)),(2271,.inr (7,4,[8])),(1320,.inr (5,7,[8,8,0,-8,-8,-8,8])),(1293,.inr (2,6,[-8,0,-8,8,0,-8,8])),(1337,.inr (0,1,[-8,-8,-8,8,8])),(1311,.inr (0,3,[-8,-8,-8,8,8])),(1315,.inr (3,2,[8])),(3240,.inr (0,1,[4,0,4,-4,4,4,-4])),(3213,.inr (0,1,[8,0,0,-8,8])),(3257,.inr (2,6,[8,8,0,-8,0,-8,8])),(3231,.inr (0,3,[4,8,12,-8,0,16,-8])),(3235,.inr (1,4,[-8,-8,8,8,0,8,-8])),(3220,.inr (4,6,[8])),(424,.inr (5,6,[8])),(397,.inr (0,3,[8,0,0,-8,8,8])),(441,.inr (0,7,[-4,0,0,0,0,0,4])),(415,.inr (2,6,[8,8,0,-8,0,0,8])),(419,.inr (0,3,[4,4,-4,-4,4,4,4])),(404,.inr (6,7,[-8,8,0,-8,-8,-8,8])),(434,.inr (2,0,[8]))]
    [⟨_,exclude8_4 R step⟩,⟨_,exclude8_8 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_10 : R [2282,3994,2128,3384,1672,3976] := by
  exact step [2282,3994,2128,3384,1672,3976] 8301832
    #[(2120,.inr (0,4,[8])),(3336,.inr (0,6,[-8,0,0,0,8,0,8])),(3361,.inr (1,6,[8])),(1416,.inr (0,2,[16,0,-8,8,-8,-8])),(1441,.inr (0,6,[8,0,0,8])),(1460,.inr (4,2,[8])),(2696,.inr (0,1,[-8,-8,-8,8,0,0,8])),(2721,.inr (0,2,[-8,-8,0,0,0,8])),(2740,.inr (0,2,[-16,-16,0,8,-8,16,-8])),(2710,.inr (6,5,[8])),(3912,.inr (5,6,[-8,0,0,0,0,0,8])),(3937,.inr (5,7,[-8,0,0,0,-8,0,8])),(3956,.inr (0,2,[-8,-8,0,8,-8,8])),(3926,.inl (0,2250430)),(3946,.inr (2,7,[8])),(1992,.inr (0,2,[-16,0,8,8,-8,24])),(2017,.inr (2,6,[8,0,0,0,8,-8])),(2036,.inr (0,3,[8,0,8,0,8,8,-8])),(2006,.inr (0,2,[-8,0,0,8,-8,8])),(2026,.inr (0,6,[8,-8,0,0,8])),(2045,.inr (5,3,[8])),(200,.inr (1,3,[8])),(225,.inr (2,3,[8,0,-8,8,0,-8,8])),(244,.inr (2,6,[8,0,0,0,8,-8,8])),(214,.inr (5,7,[-8,8,0,0,-8])),(234,.inr (0,3,[8,-8,0,8,0,8])),(253,.inr (0,6,[8,-8,8,8,0,8])),(223,.inr (7,0,[8]))]
    [⟨_,exclude8_4 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_11 : R [2282,3994,3953,2128,1672,3976] := by
  exact step [2282,3994,3953,2128,1672,3976] 13957328
    #[(1680,.inr (0,3,[8])),(2256,.inr (0,2,[-8,0,0,0,8,8])),(2266,.inr (2,4,[8])),(3856,.inr (0,2,[16,-8,24,-8,-8,32,-32])),(3866,.inr (4,6,[-8,0,0,0,0,-8,8])),(3875,.inr (3,7,[8])),(976,.inr (4,7,[8,0,0,0,-8])),(986,.inr (0,7,[8,0,0,0,0,8])),(995,.inl (1,14599816)),(1020,.inr (4,1,[8])),(2640,.inr (2,3,[8,8,-24,0,-8,-24,24])),(2650,.inr (0,2,[-8,-8,0,0,8])),(2659,.inr (0,3,[8,8,-8,0,0,0,8])),(2684,.inl (2,14599816)),(2639,.inr (7,5,[8])),(3408,.inl (0,14599816)),(3418,.inr (5,7,[-8,0,0,0,0,-8,8])),(3427,.inr (2,6,[8,8,-16,0,0,-16,16])),(3452,.inr (2,6,[4,4,-12,0,0,-16,16])),(3407,.inr (1,5,[4,0,0,4])),(3433,.inr (1,6,[8])),(400,.inr (2,6,[8])),(410,.inr (0,7,[-8,0,0,0,0,-8,8])),(419,.inr (0,2,[-16,-8,0,-8,-8,-8,8])),(444,.inl (3,14599816)),(399,.inr (0,7,[-4,0,0,0,0,0,4])),(425,.inr (1,4,[16,-8,0,8,16,8,-8])),(437,.inr (5,0,[8]))]
    [⟨_,exclude8_6 R step⟩,⟨_,exclude8_8 R step⟩,⟨_,exclude8_9 R step⟩,⟨_,exclude8_10 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_12 : R [2282,3994,2128,1672,3976] := by
  exact step [2282,3994,2128,1672,3976] 16050384
    #[(1680,.inr (0,3,[8])),(2256,.inr (0,2,[-8,0,8,8,16,-8])),(2266,.inr (2,4,[8])),(3344,.inr (0,7,[-8,0,8,8,8])),(3354,.inr (4,7,[-8,0,0,0,-8,8])),(3363,.inr (3,6,[8])),(912,.inr (4,6,[8,0,0,-8])),(922,.inr (0,6,[8,0,0,0,8])),(931,.inl (1,16434824)),(948,.inr (4,1,[8])),(2640,.inr (2,3,[8,8,-8,-8,-8,8])),(2650,.inr (0,2,[-8,-8,0,8])),(2659,.inr (0,3,[8,8,0,0,8])),(2676,.inl (2,16434824)),(2638,.inr (6,5,[8])),(3920,.inl (0,16434824)),(3930,.inr (5,6,[-8,0,0,0,-8,8])),(3939,.inr (2,7,[8,8,-8,0,-8,8])),(3956,.inr (2,7,[4,4,0,0,-4,4])),(3918,.inl (4,16434824)),(3945,.inr (1,7,[8])),(464,.inr (2,7,[8])),(474,.inr (0,6,[-8,0,0,0,-8,8])),(483,.inr (0,7,[8,0,0,8,8])),(500,.inl (3,16434824)),(462,.inr (0,6,[-4,0,4,0,4])),(489,.inr (2,6,[-8,8,0,-8,-8,8])),(509,.inr (5,0,[8]))]
    [⟨_,exclude8_6 R step⟩,⟨_,exclude8_8 R step⟩,⟨_,exclude8_9 R step⟩,⟨_,exclude8_10 R step⟩,⟨_,exclude8_11 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_13 : R [2282,2289,2128,1672,3976] := by
  exact step [2282,2289,2128,1672,3976] 16362080
    #[(800,.inr (0,1,[8])),(2656,.inr (0,3,[4,4,0,0,4])),(2636,.inr (4,5,[8])),(1376,.inr (0,3,[8,8])),(1356,.inr (0,2,[-8,-8,0,0,8])),(1385,.inr (1,2,[8])),(1696,.inr (1,4,[-8,0,0,0,8])),(1676,.inr (0,3,[8,0,0,8])),(1705,.inr (0,2,[8,-8,0,8])),(1685,.inr (5,3,[8])),(3296,.inr (2,3,[8,0,8,0,-8])),(3276,.inr (0,2,[-4,0,-4,0,8])),(3305,.inr (0,1,[-8,8,-8,0,8])),(3285,.inr (0,2,[-8,8,-8,0,8])),(3290,.inr (2,6,[8])),(4000,.inr (1,4,[-8,0,0,0,0,8])),(3980,.inr (0,3,[8,0,0,8,8,-8])),(4009,.inr (0,2,[8,-8,0,8,8,-8])),(3989,.inr (0,1,[8,-8,0,8,8,-8])),(3994,.inl (0,16434824)),(4019,.inr (3,7,[8])),(480,.inr (4,7,[8])),(460,.inr (1,4,[-8,0,8,-8,-8,8])),(489,.inr (1,5,[-8,0,8,-8,-8,8])),(469,.inr (0,1,[4,-4,-4,8,8,-4])),(474,.inr (0,1,[8,0,-8,8,16,-8])),(499,.inr (5,7,[8,8,-8,0,8])),(510,.inr (6,0,[8]))]
    [⟨_,exclude8_12 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_14 : R [2282,2865,2128,1672,3976] := by
  exact step [2282,2865,2128,1672,3976] 14473424
    #[(1680,.inr (0,3,[8])),(2256,.inr (0,2,[-8,0,0,8,8])),(2266,.inr (2,4,[8])),(2832,.inr (1,5,[8,0,0,-8])),(2842,.inr (0,1,[-4,-4,0,8])),(2851,.inr (3,5,[8])),(848,.inr (2,3,[8,8,0,-8])),(858,.inr (0,2,[-8,-8,0,8])),(867,.inr (0,3,[8,8,0,0,8])),(876,.inr (4,1,[8])),(3664,.inr (4,7,[8,0,0,-8])),(3674,.inr (0,7,[8,0,0,0,8])),(3683,.inl (1,14599816)),(3692,.inr (6,7,[8,0,8])),(3661,.inr (5,7,[8])),(3536,.inr (0,3,[8,0,0,0,8,-8])),(3546,.inl (0,16434824)),(3555,.inr (0,1,[8,0,0,8,8,-8])),(3564,.inr (0,1,[4,-4,0,8,4,-4])),(3533,.inr (0,2,[8,-8,0,8,8,-8])),(3577,.inr (1,6,[8])),(400,.inr (2,6,[8])),(410,.inr (0,7,[-8,0,0,0,-8,8])),(419,.inr (0,1,[-4,-4,-4,4])),(428,.inr (0,1,[-8,0,-8])),(397,.inr (2,7,[-8,8,0,-8,-8,8])),(441,.inr (0,7,[-4,0,0,0,0,4])),(439,.inr (7,0,[8]))]
    [⟨_,exclude8_12 R step⟩,⟨_,exclude8_13 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_15 : R [2282,2128,2872,1672,3976] := by
  exact step [2282,2128,2872,1672,3976] 7532112
    #[(656,.inr (0,1,[8])),(3664,.inr (0,2,[-8,-8,16,-8,8])),(3658,.inr (2,7,[8])),(3536,.inr (0,3,[8,0,0,0,8,-8])),(3530,.inr (0,2,[-8,0,0,0,0,8])),(3577,.inr (1,6,[8])),(2960,.inr (0,3,[4,0,4,-4,8,-4])),(2954,.inr (2,3,[8,0,8,-8,8,-8])),(3001,.inr (1,4,[-8,8,-16,16,-8,8])),(2999,.inr (7,5,[8])),(2384,.inr (1,5,[8,0,-8])),(2378,.inr (5,6,[-8,8,-8,8,-8,8])),(2425,.inl (1,14599816)),(2423,.inr (0,1,[-4,-4,8,0,4,-4])),(2414,.inr (6,4,[8])),(1808,.inr (0,2,[-8,0,8,0,8])),(1802,.inr (1,5,[8,-8])),(1849,.inl (0,14599816)),(1847,.inr (0,1,[-8,0,8,0,8,-8])),(1838,.inr (1,4,[8,0,-8,8,-8,8])),(1829,.inr (5,3,[8])),(208,.inr (2,3,[8])),(202,.inr (0,2,[-4,0,0,0,4])),(249,.inr (0,3,[8,-8,16,-8,8])),(247,.inr (0,2,[-8,0,0,0,8,-8])),(238,.inr (0,1,[-8,0,8,-8,8,-8])),(229,.inr (1,4,[-8,8,-8])),(220,.inr (4,0,[8]))]
    [⟨_,exclude8_13 R step⟩,⟨_,exclude8_14 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_16 : R [2282,2128,1672,3976] := by
  exact step [2282,2128,1672,3976] 16308432
    #[(1680,.inr (0,3,[8])),(2256,.inr (0,2,[-8,0,8,8])),(2266,.inr (2,4,[8])),(2832,.inr (1,5,[8,0,-8])),(2842,.inr (0,1,[-4,-4,8])),(2851,.inr (3,5,[8])),(848,.inr (2,3,[8,8,-8])),(858,.inr (0,2,[-8,-8,8])),(867,.inr (0,3,[8,8,0,8])),(876,.inr (4,1,[8])),(3152,.inr (4,6,[8,0,-8])),(3162,.inr (0,6,[8,0,0,8])),(3171,.inl (1,16434824)),(3180,.inl (2,16434824)),(3149,.inr (5,6,[8])),(3984,.inr (0,3,[8,0,0,8,-8])),(3994,.inl (0,16434824)),(4003,.inr (0,1,[8,0,8,8,-8])),(4012,.inr (0,1,[4,-4,8,4,-4])),(3981,.inr (0,2,[8,-8,8,8,-8])),(4017,.inr (1,7,[8])),(464,.inr (2,7,[8])),(474,.inr (0,6,[-8,0,0,-8,8])),(483,.inr (0,7,[8,0,8,8])),(492,.inl (3,16434824)),(461,.inr (2,6,[-8,8,-8,-8,8])),(497,.inr (0,6,[-4,0,0,0,4])),(510,.inr (6,0,[8]))]
    [⟨_,exclude8_12 R step⟩,⟨_,exclude8_13 R step⟩,⟨_,exclude8_14 R step⟩,⟨_,exclude8_15 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_17 : R [3882,3450,3994,2737,2128,1672,3976] := by
  exact step [3882,3450,3994,2737,2128,1672,3976] 16082696
    #[(2120,.inr (0,4,[8])),(1800,.inr (0,1,[-8,0,0,0,0,8,8])),(1825,.inr (1,3,[8])),(3272,.inr (0,1,[8,-8,-8,0,0,8,-8])),(3297,.inr (1,4,[-8,8,8,0,0,-8,8])),(3292,.inr (4,6,[8])),(1416,.inr (0,2,[4,-4,-4,4,0,4,4,-4])),(1441,.inr (0,1,[-4,-8,-4,12,-4,4,12,-8])),(1436,.inr (1,4,[8,16,8,-8,8])),(1459,.inr (3,2,[8])),(2696,.inr (0,1,[-4,-8,-4,8,0,8,8,-4])),(2721,.inr (0,1,[4,-4,-4,-8,-4,8,-8,8])),(2716,.inl (0,16434824)),(2739,.inr (0,2,[8,0,0,0,-8,0,8])),(2710,.inr (6,5,[8])),(3912,.inr (0,1,[2,-6,-4,-56,-4,6,-56,56])),(3937,.inr (0,1,[1,-6,-4,9,-3,7,9,-8])),(3932,.inr (1,4,[-8,0,0,0,8,0,-8,8])),(3955,.inr (0,2,[-8,-8,-8,24,8,8,16,-16])),(3926,.inr (1,4,[-4,8,4,0,8])),(3946,.inr (2,7,[8])),(456,.inr (1,7,[8])),(481,.inr (0,2,[-4,-4,-4,-12,0,0,-12,16])),(476,.inr (0,2,[-8,-8,-8,24,0,0,16,-16])),(499,.inr (0,1,[8,-8,0,0,-8,8,8])),(470,.inr (0,1,[1,-7,-4,-3,-3,7,-3,5])),(490,.inr (0,1,[2,-8,-4,4,-2,8,4,-2])),(509,.inr (5,0,[8]))]
    [⟨_,exclude8_16 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_18 : R [3882,3994,2737,2128,1672,3976] := by
  exact step [3882,3994,2737,2128,1672,3976] 6184136
    #[(1608,.inr (0,3,[8])),(3272,.inr (1,5,[8,0,0,8,0,-8])),(3289,.inr (1,6,[8])),(2952,.inr (0,1,[-8,-8,0,0,8,0,8])),(2969,.inr (1,4,[8,8,0,0,0,8,-8])),(2995,.inr (3,5,[8])),(2376,.inr (0,7,[-8,0,0,8,8,0,8])),(2393,.inr (4,7,[-8,0,0,8,0,-8,8])),(2419,.inr (0,3,[-8,0,8,8,8,8,-8])),(2414,.inr (6,4,[8])),(3848,.inr (0,3,[-16,8,0,8,8,8,8])),(3865,.inr (2,7,[-8,8,0,8,0,-8,8])),(3891,.inr (0,2,[8,-8,-8,-8,0,0,8])),(3886,.inr (1,5,[-8,8,-8,8,0,-8,8])),(3877,.inr (5,7,[8])),(1480,.inr (1,5,[-8,0,0,8,0,0,8])),(1497,.inr (2,5,[-8,0,8,8])),(1523,.inr (1,5,[-4,0,0,8,0,-4,4])),(1518,.inl (0,16434824)),(1509,.inr (0,1,[4,-4,4,0,8,4,-4])),(1532,.inr (4,2,[8])),(136,.inr (1,2,[8])),(153,.inr (0,3,[-4,0,4,0,0,8,-4])),(179,.inr (2,5,[-8,0,0,8,0,-8])),(174,.inr (0,2,[8,-8,8,0,8,8])),(165,.inr (1,5,[-8,0,0,0,-8])),(188,.inr (0,3,[-16,-8,-8,-8,-8])),(151,.inr (7,0,[8]))]
    [⟨_,exclude8_17 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_19 : R [3891,3371,2298,3994,2737,2281,2833,2128,1672,3976] := by
  exact step [3891,3371,2298,3994,2737,2281,2833,2128,1672,3976] 10316488
    #[(1608,.inr (0,3,[8])),(2760,.inr (0,6,[16,0,8,0,-8,0,0,-8,0,-16,8])),(2777,.inr (1,5,[8])),(3400,.inl (1,14141064)),(3417,.inr (0,3,[8,16,-8,40,8,8,-8,-32,-8,0,16])),(3435,.inr (3,6,[8])),(1416,.inr (0,2,[-8,0,8,0,-8,0,-8,0,0,8,8])),(1433,.inr (0,1,[-8,0,8,-16,-40,-16,-8,16,0,-16,24])),(1451,.inr (0,1,[-64,-16,64,-32,-32,0,-8,-8,0,-8,16])),(1461,.inr (5,2,[8])),(3720,.inl (1,2287866)),(3737,.inr (0,6,[8,0,0,0,-24,-16,-8,8,0,-8,16])),(3755,.inr (0,2,[8,0,0,8,0,0,-8,0,0,8])),(3765,.inr (0,2,[-8,8,0,0,0,0,0,-8,0,8])),(3734,.inr (6,7,[8])),(2504,.inr (0,1,[32,-16,0,0,0,0,-8,-8,0,-8,-16])),(2521,.inr (0,2,[-88,40,32,0,40,40,16,8,-8,8,8])),(2539,.inr (0,3,[64,-40,-24,0,-40,-8,-24,24,0,-8,16])),(2549,.inr (0,6,[-8,8,0,0,-8,-8,0,0,0,0,8])),(2518,.inr (0,6,[-16,16,-8,16,0,0,0,-8,0,-8,16])),(2554,.inr (2,4,[8])),(264,.inr (1,4,[8])),(281,.inl (0,6228579)),(299,.inl (0,6226787)),(309,.inr (0,1,[-32,32,0,0,-24,-32,8,8,-16,0,-8])),(278,.inr (0,3,[-16,0,-8,0,8,8,16,0,8,-8,-8])),(314,.inr (0,3,[16,0,-8,0,8,8,0,-16,8,8,8])),(295,.inr (7,0,[8]))]
    [⟨_,exclude8_4 R step⟩,⟨_,exclude8_16 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_20 : R [3891,2298,3994,2737,2281,2833,2128,1672,3976] := by
  exact step [3891,2298,3994,2737,2281,2833,2128,1672,3976] 10083976
    #[(1096,.inr (0,2,[8])),(3720,.inr (0,1,[-32,16,0,0,0,-8,-8,0,24,16])),(3729,.inr (1,7,[8])),(3016,.inr (0,3,[8,-8,0,0,8,8,-8,8,-8])),(3025,.inr (0,6,[-4,-4,4,0,8,0,-4,4,-8,12])),(3066,.inr (2,5,[8])),(1864,.inr (0,6,[-8,-8,0,0,8,0,0,8,0,8])),(1873,.inr (0,3,[4,4,0,0,-8,-4,0,0,12,-4])),(1914,.inr (0,2,[-8,0,8,0,0,-8,0,0,8])),(1903,.inr (7,3,[8])),(3272,.inr (0,1,[32,16,0,0,0,-8,-8,0,-8,-16])),(3281,.inr (0,3,[8,8,0,0,-8,-8,0,0,16,-8])),(3322,.inr (0,1,[-32,-16,32,0,0,-8,-8,0,-8,16])),(3311,.inr (0,2,[8,8,0,8,0,-8,0,0,16,-8])),(3293,.inr (5,6,[8])),(2440,.inr (0,6,[4,4,0,0,-12,-8,4,-4,12,-4])),(2449,.inr (0,3,[-8,-8,0,0,8,8,0,8,-8,8])),(2490,.inr (0,2,[4,4,-4,-4,-4,-4,0,0,8])),(2479,.inl (1,2280922)),(2461,.inl (2,16434824)),(2483,.inr (3,4,[8])),(264,.inr (1,4,[8])),(273,.inr (0,1,[-16,16,0,0,-32,-8,24,-16,24,-16])),(314,.inr (0,3,[-8,8,8,0,-16,-8,8,-8,16,-8])),(303,.inr (0,2,[4,24,32,0,-12,-28,-12,-20,20,12])),(285,.inl (0,6226787)),(307,.inr (0,2,[8,-16,-8,0,16,8,-8,16,-8,8])),(294,.inr (6,0,[8]))]
    [⟨_,exclude8_4 R step⟩,⟨_,exclude8_16 R step⟩,⟨_,exclude8_19 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_21 : R [3891,3994,2737,2281,2833,2128,1672,3976] := by
  exact step [3891,3994,2737,2281,2833,2128,1672,3976] 9395848
    #[(1096,.inr (0,2,[8])),(3720,.inr (0,1,[-32,16,0,0,-8,-8,0,24,16])),(3729,.inr (1,7,[8])),(3016,.inr (0,3,[8,-8,0,8,8,-8,8,-8])),(3025,.inr (0,6,[-4,-4,-4,4,0,0,4,-8,12])),(3066,.inr (2,5,[8])),(3400,.inr (0,3,[-8,-8,0,8,0,0,8,0,8])),(3409,.inr (0,1,[-32,-16,0,0,-8,24,0,-8,16])),(3450,.inr (0,2,[8,8,0,0,0,-8,0,8])),(3439,.inr (7,6,[8])),(1928,.inr (0,1,[32,16,0,0,-8,-8,0,-8,-16])),(1937,.inr (0,3,[8,8,0,-8,-8,0,0,16,-8])),(1978,.inr (0,1,[-32,-16,32,-32,-8,24,0,56,-48])),(1967,.inr (0,2,[8,8,8,0,-8,0,0,16,-8])),(1973,.inr (5,3,[8])),(2248,.inr (0,1,[16,0,0,0,-8,-8,0,-8])),(2257,.inr (0,6,[-8,-8,0,8,8,0,8,-8,8])),(2298,.inl (0,16434824)),(2287,.inr (0,6,[8,0,8,0,-8,0,0,8])),(2293,.inr (0,2,[-8,8,-8,-8,0,0,0,8])),(2270,.inr (6,4,[8])),(264,.inr (1,4,[8])),(273,.inr (0,1,[-16,16,0,-32,-8,24,-16,24,-16])),(314,.inr (0,3,[-8,8,-8,-24,-8,16,-8,16,-8])),(303,.inr (0,2,[4,24,-32,-44,-28,20,-20,20,12])),(309,.inr (0,1,[-32,32,-24,-32,8,8,-16,0,-8])),(286,.inr (0,2,[8,-16,8,24,8,-16,16,-8,8])),(291,.inr (3,0,[8]))]
    [⟨_,exclude8_20 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_22 : R [3994,2737,2281,2833,2128,1672,3976] := by
  exact step [3994,2737,2281,2833,2128,1672,3976] 15854216
    #[(1096,.inr (0,2,[8])),(2696,.inr (0,6,[8,-16,-8,0,0,0,-16,16])),(2705,.inr (1,5,[8])),(3400,.inr (0,3,[-8,24,-8,-8,8,0,40,-24])),(3409,.inr (0,1,[16,-24,16,8,-24,16,-32,24])),(3434,.inr (2,6,[8])),(1928,.inr (0,1,[32,-8,32,8,-24,16,-48,8])),(1937,.inr (0,3,[8,-16,8,0,-8,8,-16,16])),(1962,.inr (0,2,[-8,0,-8,0,0,0,8])),(1973,.inr (5,3,[8])),(2248,.inr (0,1,[-8,-8,0,0,0,8,0,8])),(2257,.inr (0,6,[-8,-16,-8,0,8,0,-8,16])),(2282,.inl (1,16434824)),(2293,.inr (0,2,[-8,-8,8,8,-8,8,-8,8])),(2270,.inr (6,4,[8])),(3848,.inr (0,1,[-16,-24,16,8,-8,16,-32,40])),(3857,.inr (0,3,[8,-24,-8,-8,0,0,-8,16])),(3882,.inl (2,16434824)),(3893,.inr (0,6,[-8,0,8,8,-8,8,-8,8])),(3870,.inl (3,16434824)),(3875,.inr (3,7,[8])),(456,.inr (1,7,[8])),(465,.inl (0,9911825)),(490,.inr (0,6,[-4,-4,-4,0,0,0,-4,8])),(501,.inr (0,2,[-4,8,8,4,-8,4,4,-4])),(478,.inr (0,3,[8,-8,-16,-8,8,0,16])),(483,.inr (0,2,[-8,-32,8,0,-8,0,-40,40])),(508,.inr (4,0,[8]))]
    [⟨_,exclude8_4 R step⟩,⟨_,exclude8_16 R step⟩,⟨_,exclude8_18 R step⟩,⟨_,exclude8_21 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_23 : R [3994,2737,2281,2128,1672,3976] := by
  exact step [3994,2737,2281,2128,1672,3976] 7535696
    #[(656,.inr (0,1,[8])),(3152,.inr (0,1,[-8,-8,-8,-8,8,0,8])),(3146,.inr (2,6,[8])),(3984,.inl (0,16431184)),(3978,.inr (0,2,[-8,0,0,0,0,0,8])),(4017,.inr (1,7,[8])),(3024,.inr (0,3,[4,4,-4,0,0,12,-8])),(3018,.inr (2,3,[8,-16,-8,0,0,-8,8])),(3057,.inr (2,7,[8,0,-8])),(3070,.inr (6,5,[8])),(2384,.inr (0,1,[-4,8,0,-4,8,12,-8])),(2378,.inl (1,16434824)),(2417,.inr (0,1,[-8,-8,8,0,8,-8,8])),(2430,.inr (0,7,[-8,0,8,0,8])),(2415,.inr (7,4,[8])),(1808,.inr (0,2,[-8,8,0,0,8,16,-8])),(1802,.inr (2,5,[8,-8,0,-8,0,-8,8])),(1841,.inr (0,3,[8,0,-8,-8,0,8])),(1854,.inr (0,1,[-8,-8,0,0,8])),(1839,.inr (0,6,[8,8,0,-8,0,8])),(1829,.inr (5,3,[8])),(208,.inr (2,3,[8])),(202,.inr (0,2,[-4,4,0,0,0,8,-4])),(241,.inr (0,3,[4,0,-4,-4,4,8])),(254,.inr (0,2,[-8,0,0,0,0,8,-8])),(239,.inr (0,1,[-8,16,-8,0,0,24,-24])),(229,.inr (2,7,[8,0,8,0,8,-8,8])),(220,.inr (4,0,[8]))]
    [⟨_,exclude8_16 R step⟩,⟨_,exclude8_22 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_24 : R [3994,2737,2128,1672,3976] := by
  exact step [3994,2737,2128,1672,3976] 14562128
    #[(2704,.inr (0,5,[8])),(848,.inr (4,5,[8,0,0,-8])),(874,.inr (2,1,[8])),(1616,.inr (0,3,[4,0,0,0,4])),(1642,.inr (2,7,[8,0,8,0,-8,8])),(1613,.inr (5,3,[8])),(2256,.inr (0,2,[-8,0,0,8,8])),(2282,.inl (0,16434824)),(2253,.inl (2,16434824)),(2265,.inr (1,4,[8])),(3856,.inr (0,6,[-8,0,0,8,0,8])),(3882,.inl (1,16434824)),(3853,.inr (0,5,[-4,-4,4,4,-4,8])),(3865,.inr (4,5,[-8,8,8])),(3875,.inr (3,7,[8])),(3536,.inr (0,3,[8,0,0,0,8,-8])),(3562,.inr (0,6,[-8,0,-8,0,0,8])),(3533,.inr (0,5,[-8,0,0,0,0,8])),(3545,.inr (0,3,[-8,0,0,0,0,8])),(3555,.inr (0,1,[8,0,0,8,8,-8])),(3580,.inr (4,6,[8])),(400,.inr (2,6,[8])),(426,.inr (0,1,[-8,0,-8])),(397,.inr (1,4,[8,0,8,8])),(409,.inr (4,7,[-8,0,0,-8,-8,8])),(419,.inr (0,6,[8,0,0,8,8])),(444,.inr (5,7,[-8,0,-8,-8])),(439,.inr (7,0,[8]))]
    [⟨_,exclude8_16 R step⟩,⟨_,exclude8_18 R step⟩,⟨_,exclude8_23 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_25 : R [2737,2297,2128,2864,1672,3976] := by
  exact step [2737,2297,2128,2864,1672,3976] 6211464
    #[(3144,.inr (0,6,[8])),(1928,.inr (1,4,[-8,-8,8,-8,8,0,8])),(1969,.inr (1,3,[8])),(2248,.inr (0,1,[-8,0,0,8,0,8])),(2289,.inr (6,7,[8,0,-8])),(2270,.inr (6,4,[8])),(2824,.inr (0,1,[8,8,-8,16,-16,8,-8])),(2865,.inr (0,1,[-8,8,0,8])),(2846,.inr (0,3,[-8,0,0,0,8])),(2851,.inr (3,5,[8])),(3912,.inr (0,3,[8,0,0,8,-8,8,-8])),(3953,.inr (2,7,[8,-8])),(3934,.inr (0,1,[-8,0,-8,0,8])),(3939,.inr (1,4,[-8,0,0,-8,8,-8,8])),(3948,.inr (4,7,[8])),(1480,.inr (1,4,[8,-8,8,-8,8,-8])),(1521,.inr (5,7,[8,-8])),(1502,.inr (1,4,[4,-4,8,-4,4,-4,4])),(1507,.inr (0,3,[-8,0,-8,0,0,8])),(1516,.inr (0,5,[-8,0,-8,0,0,8])),(1533,.inr (5,2,[8])),(136,.inr (1,2,[8])),(177,.inr (0,5,[-8,0,0,-8,8])),(158,.inr (2,5,[-8,0,0,-8,8,-8])),(163,.inr (0,2,[8,0,0,8,0,8])),(172,.inr (1,4,[8,-8,8,-8,16,-8,8])),(189,.inr (0,3,[-4,0,0,4,-4,8,-4])),(151,.inr (7,0,[8]))]
    []
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_26 : R [2737,2128,2864,1672,3976] := by
  exact step [2737,2128,2864,1672,3976] 14468776
    #[(1384,.inr (0,2,[8])),(1704,.inr (1,5,[-8,0,0,0,8])),(1685,.inr (5,3,[8])),(2280,.inr (0,5,[-8,0,8,0,8])),(2261,.inl (1,16434824)),(2266,.inr (2,4,[8])),(808,.inr (2,5,[-8,0,8])),(789,.inr (0,5,[-8,-8,0,8])),(794,.inr (0,3,[-8,-8,0,8])),(803,.inr (3,1,[8])),(3688,.inl (0,14599816)),(3669,.inr (6,7,[8,8])),(3674,.inr (0,7,[8,8,8,-8,8])),(3683,.inl (3,16434824)),(3660,.inr (4,7,[8])),(3560,.inr (1,5,[-8,0,0,0,0,8])),(3541,.inr (0,6,[-8,0,8,-8,0,8])),(3546,.inl (2,16434824)),(3555,.inr (0,1,[8,0,8,0,8,-8])),(3532,.inr (0,3,[8,-8,0,8,8,-8])),(3577,.inr (1,6,[8])),(424,.inr (5,6,[8])),(405,.inr (0,1,[-8,0,8,-8])),(410,.inr (0,7,[-8,0,0,0,-8,8])),(419,.inr (0,6,[8,0,8,0,8])),(396,.inr (1,5,[8,0,0,8])),(441,.inr (0,7,[-4,0,0,0,0,4])),(439,.inr (7,0,[8]))]
    [⟨_,exclude8_4 R step⟩,⟨_,exclude8_16 R step⟩,⟨_,exclude8_24 R step⟩,⟨_,exclude8_25 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_27 : R [2737,2128,1672,3976] := by
  exact step [2737,2128,1672,3976] 14570192
    #[(1680,.inr (0,3,[8])),(720,.inr (0,3,[4,0,0,4])),(730,.inr (2,1,[8])),(2640,.inr (4,5,[8,0,-8])),(2650,.inr (0,5,[8,0,0,8])),(2635,.inr (3,5,[8])),(2384,.inr (1,5,[8,0,-8])),(2394,.inr (0,7,[-8,8,8,-8,8])),(2379,.inr (4,7,[-8,8,0,-8,8])),(2409,.inr (1,4,[8])),(3856,.inr (0,6,[-8,0,8,0,8])),(3866,.inr (0,5,[-8,8,8,-8,8])),(3851,.inr (4,5,[-8,8,0,-8,8])),(3881,.inr (0,5,[-4,4,4,0,4])),(3877,.inr (5,7,[8])),(3536,.inr (0,3,[8,0,0,8,-8])),(3546,.inl (0,16434824)),(3531,.inr (0,3,[-8,0,0,0,8])),(3561,.inr (0,5,[-8,0,0,0,8])),(3557,.inr (0,7,[8,8,8])),(3580,.inr (4,6,[8])),(400,.inr (2,6,[8])),(410,.inr (0,7,[-8,0,0,-8,8])),(395,.inr (4,7,[-8,0,-8,-8,8])),(425,.inr (1,4,[8,8,8])),(421,.inl (1,16434824)),(444,.inr (5,7,[-8,-8,-8])),(439,.inr (7,0,[8]))]
    [⟨_,exclude8_24 R step⟩,⟨_,exclude8_26 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_28 : R [3452,2128,2744,1672,3976] := by
  exact step [3452,2128,2744,1672,3976] 11257736
    #[(3144,.inr (0,6,[8])),(1928,.inr (0,3,[-8,8,8,-8,16])),(1969,.inr (1,3,[8])),(2248,.inr (0,1,[-8,0,8,0,8])),(2289,.inr (0,2,[-4,-4,0,4,4])),(2270,.inr (6,4,[8])),(3848,.inr (0,2,[-8,-8,0,8,0,8])),(3889,.inr (1,5,[8,8])),(3870,.inr (0,6,[-8,-8,0,8,-8,8])),(3875,.inr (3,7,[8])),(1480,.inr (0,3,[8,8,8,-8,8,-8])),(1521,.inr (0,5,[8,8,8])),(1502,.inr (0,3,[4,8,8,-8,12,-4])),(1507,.inr (1,4,[-8,-8,-8,8,-8,8])),(1532,.inr (4,2,[8])),(2696,.inr (0,6,[-8,0,0,8,0,8])),(2737,.inl (2,16434824)),(2718,.inr (0,5,[8,8,8,-8,8])),(2723,.inl (1,16434824)),(2748,.inr (0,3,[8,0,8,-8,8])),(2711,.inr (7,5,[8])),(328,.inr (1,5,[8])),(369,.inl (0,16434824)),(350,.inr (0,6,[-4,0,0,4,-4,4])),(355,.inr (0,5,[8,0,8,0,8])),(380,.inr (0,6,[-8,8])),(343,.inr (0,2,[-4,0,0,4])),(362,.inr (2,0,[8]))]
    [⟨_,exclude8_4 R step⟩,⟨_,exclude8_16 R step⟩,⟨_,exclude8_27 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_29 : R [3865,2128,2744,1672,3976] := by
  exact step [3865,2128,2744,1672,3976] 5666696
    #[(3144,.inr (0,6,[8])),(1928,.inr (1,4,[8,8,0,0,0,-8])),(1969,.inr (1,3,[8])),(3784,.inr (0,5,[8,0,0,8,-8])),(3825,.inr (5,6,[-8,0,0,-8,8])),(3806,.inr (6,7,[8])),(2504,.inr (0,3,[8,-8])),(2545,.inr (0,5,[8,-8,0,8,-8,8])),(2526,.inr (0,7,[8,-8,0,0,0,8])),(2555,.inr (3,4,[8])),(2824,.inr (2,3,[8,-8,0,-8])),(2865,.inr (2,5,[8,-8,0,0,-8,8])),(2846,.inr (0,5,[8,-8,0,0,0,8])),(2875,.inr (1,4,[8,0,0,-8,8])),(2855,.inr (7,5,[8])),(1352,.inr (0,3,[4,-4,4,-4,4])),(1393,.inl (0,16434824)),(1374,.inr (4,7,[8,-8,0,-8,0,8])),(1403,.inr (0,3,[-8,0,0,8])),(1383,.inr (0,3,[8,0,8,-8,8])),(1388,.inr (4,2,[8])),(136,.inr (1,2,[8])),(177,.inr (0,3,[8,-8,8,0,0,8])),(158,.inr (0,1,[8,-8,8,0,0,8])),(187,.inr (0,3,[-2,-2,2,0,4])),(167,.inr (0,3,[-4,-4,0,0,4])),(172,.inr (1,5,[-8,0,-8])),(149,.inr (5,0,[8]))]
    [⟨_,exclude8_27 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_30 : R [2128,2744,1672,3976] := by
  exact step [2128,2744,1672,3976] 15834000
    #[(3216,.inr (0,6,[8])),(2960,.inl (0,14137424)),(2994,.inr (2,5,[8])),(848,.inr (4,5,[8,-8])),(882,.inr (0,5,[4,0,4,0,4])),(878,.inr (6,1,[8])),(1616,.inr (0,3,[4,0,0,4])),(1650,.inr (4,5,[8,-8,8,-8,8])),(1646,.inr (0,1,[8,0,8,-8,8])),(1613,.inr (5,3,[8])),(2256,.inr (0,2,[-8,8,0,8])),(2290,.inr (1,5,[8,-8,8,-8,8])),(2286,.inr (0,3,[-8,8,-8,16,-8])),(2253,.inr (4,7,[-8,0,-8,8])),(2265,.inr (1,4,[8])),(3856,.inr (0,6,[-8,8,0,0,8])),(3890,.inr (0,6,[-4,4,0,0,4])),(3886,.inl (1,16434824)),(3853,.inr (0,3,[-4,4,-4,8])),(3865,.inl (2,16434824)),(3875,.inr (3,7,[8])),(464,.inr (2,7,[8])),(498,.inr (5,6,[-8,0,-8])),(494,.inr (2,6,[-8,0,-8])),(461,.inr (0,3,[-8,0,-8,8])),(473,.inr (4,6,[-8,-8,0,-8,8])),(483,.inr (0,7,[8,8,0,8])),(508,.inr (4,0,[8]))]
    [⟨_,exclude8_4 R step⟩,⟨_,exclude8_28 R step⟩,⟨_,exclude8_29 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_31 : R [3994,2289,2128,3952,1672,3976] := by
  exact step [3994,2289,2128,3952,1672,3976] 6212808
    #[(1608,.inr (0,3,[8])),(3272,.inr (2,6,[8,0,0,0,0,-8])),(3289,.inr (1,6,[8])),(2440,.inr (4,7,[-8,0,0,0,0,0,8])),(2457,.inr (1,4,[4,0,4])),(2483,.inr (3,4,[8])),(2824,.inl (2,14527233)),(2841,.inr (4,7,[-4,0,0,-4,4,-4,4])),(2867,.inr (1,4,[4,0,4,0,-4,0,4])),(2854,.inr (6,5,[8])),(3912,.inr (0,1,[-4,-8,-4,4,4,-4,8])),(3929,.inr (4,7,[-8,0,0,-8,8,-8,8])),(3955,.inl (2,2249982)),(3942,.inr (0,3,[8,0,0,8,-8,8])),(3948,.inr (4,7,[8])),(1480,.inr (2,6,[-8,0,0,0,0,0,8])),(1497,.inr (0,2,[4,0,-4,4,0,8,-4])),(1523,.inr (2,6,[-4,-4,0,0,0,-8,8])),(1510,.inl (0,6967870)),(1516,.inr (0,5,[-4,0,-4,0,4,4])),(1533,.inr (5,2,[8])),(136,.inr (1,2,[8])),(153,.inr (0,3,[-4,0,0,0,0,4])),(179,.inr (0,2,[4,0,-4,4,0,8])),(166,.inr (0,1,[4,-4,-4,8,0,0,4])),(172,.inr (0,1,[2,0,-4,6,2,4,-2])),(189,.inl (1,16201808)),(151,.inr (7,0,[8]))]
    [⟨_,exclude8_4 R step⟩,⟨_,exclude8_16 R step⟩,⟨_,exclude8_30 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_32 : R [3994,2680,2128,3952,1672,3976] := by
  exact step [3994,2680,2128,3952,1672,3976] 7590800
    #[(3216,.inr (0,6,[8])),(912,.inr (3,5,[-8,8,8])),(946,.inr (2,1,[8])),(2640,.inr (2,7,[8,-8,-8,0,0,-8,8])),(2674,.inr (2,6,[8,0,0,0,-8,0,8])),(2638,.inr (6,5,[8])),(3920,.inr (2,6,[8,0,0,0,-8])),(3954,.inr (0,2,[-8,8,0,0,8,8,-8])),(3918,.inr (0,1,[-8,0,0,0,8])),(3945,.inr (1,7,[8])),(2512,.inl (0,5135816)),(2546,.inr (0,1,[-12,4,-8,12,8,4,-8])),(2510,.inr (4,7,[-8,0,-8,0,8])),(2537,.inr (0,3,[-8,0,-8,8,0,8])),(2557,.inr (5,4,[8])),(1808,.inr (0,2,[-8,0,0,8,0,8])),(1842,.inr (2,5,[8,0,8,-8,0,-8,8])),(1806,.inl (1,16434824)),(1833,.inr (0,1,[-12,0,-8,12,-4,12,-4])),(1853,.inr (0,1,[-24,-8,-8,24,-16,16,-8])),(1831,.inr (7,3,[8])),(208,.inr (2,3,[8])),(242,.inr (2,6,[4,0,4,0,-4,-4,8])),(206,.inr (2,5,[8,0,8,0,0,-8,8])),(233,.inr (2,6,[8,0,8,0,0,-8,8])),(253,.inr (2,7,[8,0,0,0,8,-8,8])),(231,.inl (0,6970824)),(220,.inr (4,0,[8]))]
    [⟨_,exclude8_30 R step⟩,⟨_,exclude8_31 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_33 : R [3994,2128,3952,1672,3976] := by
  exact step [3994,2128,3952,1672,3976] 16050384
    #[(1680,.inr (0,3,[8])),(2256,.inr (0,2,[-8,0,8,0,8])),(2266,.inr (2,4,[8])),(3344,.inr (0,7,[-8,0,8,0,0,8])),(3354,.inr (4,7,[-8,8])),(3363,.inr (3,6,[8])),(912,.inr (4,6,[8,0,-8])),(922,.inr (0,6,[8,0,0,0,8])),(931,.inl (0,16434824)),(948,.inr (4,1,[8])),(2640,.inr (4,5,[8,0,-8])),(2650,.inr (0,5,[8,0,0,0,8])),(2659,.inr (0,6,[4,0,4,-4,4,4])),(2676,.inr (4,6,[8,0,0,-8,0,8])),(2638,.inr (6,5,[8])),(3920,.inr (2,6,[8,0,0,-8])),(3930,.inr (0,7,[-8,8,0,8])),(3939,.inr (0,6,[8,0,8,-8,8])),(3956,.inr (0,3,[8,0,8,-8,8])),(3918,.inr (0,1,[-8,0,0,8])),(3945,.inr (1,7,[8])),(464,.inr (2,7,[8])),(474,.inr (0,6,[-8,0,0,0,-8,8])),(483,.inr (0,7,[8,0,8,0,8])),(500,.inr (3,5,[-8,0,-8,8,-8])),(462,.inr (0,6,[-4,4,0,0,4])),(489,.inl (1,16434824)),(509,.inr (5,0,[8]))]
    [⟨_,exclude8_31 R step⟩,⟨_,exclude8_32 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_34 : R [3994,2289,3449,2128,1672,3976] := by
  exact step [3994,2289,3449,2128,1672,3976] 15621256
    #[(1096,.inr (0,2,[8])),(3208,.inr (1,4,[8,8,8,0,0,0,-8])),(3217,.inr (1,6,[8])),(2952,.inr (0,1,[4,4,-4,-4,4,8,-8])),(2961,.inr (1,4,[-8,16,8,8,0,8,-8])),(2994,.inr (2,5,[8])),(2376,.inl (1,14527233)),(2385,.inr (0,1,[4,-28,-8,-4,4,-20,24])),(2418,.inr (0,1,[2,6,-6,-2,4,12,-8])),(2414,.inr (6,4,[8])),(1800,.inr (0,1,[-8,-16,0,0,8,-8,16])),(1809,.inr (2,6,[8,-8,-8,0,0,-8,8])),(1842,.inr (0,3,[8,-8,-8,0,0,0,8])),(1838,.inr (1,5,[-8,0,8])),(1829,.inr (5,3,[8])),(3784,.inr (1,4,[-8,0,8,0,0,0,8])),(3793,.inr (0,3,[4,-20,-4,0,4,-12,16])),(3826,.inr (1,4,[-4,8,8,0,0,4,-4])),(3822,.inl (0,414967)),(3813,.inr (0,2,[-4,-8,-4,-4,0,0,8])),(3804,.inr (4,7,[8])),(456,.inr (1,7,[8])),(465,.inr (0,3,[8,-8,-8,0,8,8])),(498,.inr (4,7,[8,8,-8,0,0,16,-8])),(494,.inl (2,14599816)),(485,.inr (2,6,[8,0,0,8,8])),(476,.inr (0,1,[4,0,-4,0,8,8,-4])),(507,.inr (3,0,[8]))]
    [⟨_,exclude8_27 R step⟩,⟨_,exclude8_30 R step⟩,⟨_,exclude8_33 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_35 : R [3994,2289,2128,1672,3976] := by
  exact step [3994,2289,2128,1672,3976] 15086960
    #[(2992,.inr (0,5,[8])),(1392,.inl (2,14599816)),(1390,.inr (6,2,[8])),(1712,.inr (0,1,[4,-4,-4,4,-4,4])),(1710,.inr (5,7,[8,0,0,0,-8,8])),(1685,.inr (5,3,[8])),(2288,.inr (0,1,[8,0,-8])),(2286,.inr (1,5,[-8,0,8])),(2261,.inl (0,16434824)),(2266,.inr (2,4,[8])),(816,.inr (2,6,[-8,0,0,8])),(814,.inl (2,768929)),(789,.inr (0,5,[-8,-8,0,8,-8,8])),(794,.inr (0,3,[-8,0,0,8])),(803,.inr (3,1,[8])),(3696,.inr (0,1,[2,0,-4,4,4,-2])),(3694,.inl (4,16434824)),(3669,.inl (1,14599816)),(3674,.inr (0,1,[4,-8,-4,4,0,4])),(3683,.inr (6,7,[8,0,8])),(3660,.inr (4,7,[8])),(496,.inr (6,7,[8])),(494,.inl (3,14599816)),(469,.inl (2,16434824)),(474,.inr (0,1,[8,-8,-8,8,8])),(483,.inr (0,1,[4,0,-4,8,8,-4])),(460,.inr (1,4,[-8,0,8,-8,-8,8])),(505,.inr (1,0,[8]))]
    [⟨_,exclude8_16 R step⟩,⟨_,exclude8_27 R step⟩,⟨_,exclude8_30 R step⟩,⟨_,exclude8_33 R step⟩,⟨_,exclude8_34 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_36 : R [3818,3994,3953,2128,1672,3976] := by
  exact step [3818,3994,3953,2128,1672,3976] 15834448
    #[(2704,.inr (0,5,[8])),(3408,.inl (5,2252243)),(3434,.inr (2,6,[8])),(912,.inr (4,6,[8,0,0,0,-8])),(938,.inl (2,16434824)),(949,.inr (5,1,[8])),(1616,.inr (0,3,[4,0,0,0,0,4])),(1642,.inr (0,3,[12,-8,-12,4,0,-8,16])),(1653,.inr (0,2,[8,-8,0,0,0,0,8])),(1614,.inr (6,3,[8])),(2256,.inl (0,14598682)),(2282,.inl (1,16434824)),(2293,.inr (0,3,[-4,4,-16,0,4,-8,12])),(2254,.inl (5,16434824)),(2265,.inr (1,4,[8])),(3856,.inl (2,2252243)),(3882,.inr (0,3,[-4,4,0,0,4,4])),(3893,.inl (1,2252243)),(3854,.inr (4,5,[-8,0,0,8])),(3865,.inl (3,2252243)),(3875,.inr (3,7,[8])),(464,.inr (2,7,[8])),(490,.inl (3,16434824)),(501,.inl (4,14599816)),(462,.inr (0,3,[-6,4,0,4,0,4,-2])),(473,.inr (4,6,[-8,0,0,0,-8,-8,8])),(483,.inr (0,7,[8,0,0,0,8,8])),(508,.inr (4,0,[8]))]
    [⟨_,exclude8_4 R step⟩,⟨_,exclude8_16 R step⟩,⟨_,exclude8_27 R step⟩,⟨_,exclude8_30 R step⟩,⟨_,exclude8_33 R step⟩,⟨_,exclude8_35 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_37 : R [3994,3953,2128,1672,3976] := by
  exact step [3994,3953,2128,1672,3976] 15604904
    #[(1384,.inr (0,2,[8])),(3240,.inr (2,6,[-8,8,-8,0,8])),(3221,.inr (5,6,[8])),(936,.inl (0,16434824)),(917,.inl (2,16434824)),(946,.inr (2,1,[8])),(2152,.inl (1,6967422)),(2133,.inr (0,5,[-8,-8,0,8,-8,8])),(2162,.inl (3,5132414)),(2126,.inr (6,4,[8])),(1832,.inr (0,5,[-8,0,0,8,8])),(1813,.inl (1,16434824)),(1842,.inl (4,6967422)),(1806,.inl (5,16434824)),(1825,.inr (1,3,[8])),(3816,.inl (5,5132414)),(3797,.inl (6,16434824)),(3826,.inr (2,7,[4,-12,0,0,-16,16])),(3790,.inr (3,5,[-8,-8,8,0,-8,8])),(3809,.inl (2,5132414)),(3804,.inr (4,7,[8])),(488,.inr (5,7,[8])),(469,.inl (3,16434824)),(498,.inr (3,5,[-8,-8,8,0,-16,8])),(462,.inr (0,5,[-8,0,8])),(481,.inr (2,7,[8,0,0,8])),(476,.inr (0,7,[8,0,0,8,8])),(507,.inr (3,0,[8]))]
    [⟨_,exclude8_4 R step⟩,⟨_,exclude8_16 R step⟩,⟨_,exclude8_27 R step⟩,⟨_,exclude8_30 R step⟩,⟨_,exclude8_33 R step⟩,⟨_,exclude8_35 R step⟩,⟨_,exclude8_36 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_38 : R [3994,3385,3937,2128,1672,3976] := by
  exact step [3994,3385,3937,2128,1672,3976] 13761160
    #[(1096,.inr (0,2,[8])),(2696,.inr (3,5,[8,0,0,0,0,-8])),(2705,.inr (1,5,[8])),(3912,.inr (0,3,[-8,-8,0,8,8,0,8])),(3921,.inr (0,1,[-8,-24,0,8,8,-24,24])),(3946,.inr (2,7,[8])),(1992,.inl (1,650209)),(2001,.inl (1,4320225)),(2026,.inl (2,5161079)),(2045,.inr (5,3,[8])),(2248,.inr (0,1,[-8,-16,0,0,8,-8,16])),(2257,.inr (0,5,[-4,-20,4,8,8,-16,16])),(2282,.inl (0,16434824)),(2301,.inr (0,2,[-8,-8,0,-8,0,0,8])),(2271,.inr (7,4,[8])),(3336,.inr (0,3,[-16,8,8,0,8,16])),(3345,.inr (0,5,[-8,-16,8,8,8,-16,16])),(3370,.inr (0,2,[-8,0,0,-8,0,0,8])),(3389,.inr (0,3,[16,-8,-8,16,8])),(3359,.inr (0,2,[8,-8,-8,0,0,0,8])),(3363,.inr (3,6,[8])),(392,.inr (1,6,[8])),(401,.inr (3,5,[-8,-8,8,8,0,-16,8])),(426,.inl (1,14599816)),(445,.inl (2,16434824)),(415,.inr (0,1,[8,0,-8,0,8,8])),(419,.inr (0,6,[8,0,0,0,8,8])),(436,.inr (4,0,[8]))]
    [⟨_,exclude8_16 R step⟩,⟨_,exclude8_30 R step⟩,⟨_,exclude8_33 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_39 : R [3994,3937,2128,1672,3976] := by
  exact step [3994,3937,2128,1672,3976] 15157072
    #[(2704,.inr (0,5,[8])),(1872,.inr (2,6,[8,0,-8,-8,-8,8])),(1898,.inr (2,3,[8])),(2256,.inr (0,2,[-8,8,0,8,16,-8])),(2282,.inl (0,16434824)),(2269,.inr (5,4,[8])),(3344,.inr (0,7,[-8,8,0,8,8])),(3370,.inr (0,2,[-8,0,-8,0,0,8])),(3357,.inr (0,3,[-8,8,-8,0,8])),(3363,.inr (3,6,[8])),(912,.inr (4,6,[8,0,0,-8])),(938,.inl (1,16434824)),(925,.inr (0,1,[8,-16,8,8,-8,8])),(931,.inl (3,16434824)),(948,.inr (4,1,[8])),(3664,.inr (1,5,[-8,0,8,8])),(3690,.inl (1,14599816)),(3677,.inr (0,7,[4,-8,4,4,-4,8])),(3683,.inl (2,736225)),(3700,.inl (4,16434824)),(3662,.inr (6,7,[8])),(464,.inr (2,7,[8])),(490,.inl (2,16434824)),(477,.inr (6,7,[8,0,8,8,8,-8])),(483,.inr (0,7,[8,0,0,8,8])),(500,.inr (5,7,[8,0,-8,0,0,8])),(462,.inr (0,6,[-4,0,0,0,0,4])),(505,.inr (1,0,[8]))]
    [⟨_,exclude8_16 R step⟩,⟨_,exclude8_27 R step⟩,⟨_,exclude8_30 R step⟩,⟨_,exclude8_35 R step⟩,⟨_,exclude8_38 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_40 : R [3939,3994,2128,1672,3976] := by
  exact step [3939,3994,2128,1672,3976] 15086960
    #[(2992,.inr (0,5,[8])),(1392,.inl (2,14599816)),(1390,.inr (6,2,[8])),(1712,.inr (0,5,[-8,8,-16,8,0,8])),(1710,.inr (0,5,[-4,4,0,4,8,-4])),(1685,.inr (5,3,[8])),(2288,.inr (0,6,[-8,0,0,8,8])),(2286,.inr (6,7,[8,8])),(2261,.inl (0,16434824)),(2266,.inr (2,4,[8])),(816,.inr (2,6,[-8,0,-8,8,-8,8])),(814,.inl (6,14599816)),(789,.inr (0,5,[-8,0,0,8])),(794,.inr (0,3,[-8,0,0,8])),(803,.inr (3,1,[8])),(3696,.inr (0,5,[-4,8,-4,8,4])),(3694,.inl (5,14599816)),(3669,.inl (1,14599816)),(3674,.inr (0,5,[-8,8,0,8])),(3683,.inl (4,14599816)),(3660,.inr (4,7,[8])),(496,.inr (6,7,[8])),(494,.inl (3,14599816)),(469,.inl (2,16434824)),(474,.inr (0,6,[-8,0,0,0,-8,8])),(483,.inr (0,5,[-8,8])),(460,.inr (2,7,[8,0,-8,8,-8,8])),(505,.inr (1,0,[8]))]
    [⟨_,exclude8_16 R step⟩,⟨_,exclude8_27 R step⟩,⟨_,exclude8_30 R step⟩,⟨_,exclude8_33 R step⟩,⟨_,exclude8_35 R step⟩,⟨_,exclude8_37 R step⟩,⟨_,exclude8_39 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_41 : R [3994,2128,1672,3976] := by
  exact step [3994,2128,1672,3976] 16070768
    #[(944,.inr (0,1,[8])),(2160,.inr (2,6,[-8,-8,8,-8,8])),(2126,.inr (6,4,[8])),(1840,.inr (0,6,[-8,0,8,8])),(1806,.inl (4,16434824)),(1825,.inr (1,3,[8])),(1264,.inr (0,7,[8,0,0,-8,8])),(1230,.inr (0,6,[-8,0,0,8])),(1249,.inr (0,3,[8,0,8])),(1244,.inr (4,2,[8])),(2736,.inl (2,14599816)),(2702,.inl (1,16434824)),(2721,.inr (0,5,[8,0,8])),(2716,.inl (0,16434824)),(2707,.inr (3,5,[8])),(3952,.inl (3,16434824)),(3918,.inl (5,16434824)),(3937,.inl (6,16434824)),(3932,.inl (7,16434824)),(3923,.inr (5,6,[-8,8])),(3946,.inr (2,7,[8])),(496,.inr (6,7,[8])),(462,.inr (0,6,[-4,4,0,4])),(481,.inr (2,7,[8,-8,8,-8,8])),(476,.inr (0,7,[8,0,8,8])),(467,.inr (0,6,[-8,0,0,-8,8])),(490,.inl (2,16434824)),(509,.inr (5,0,[8]))]
    [⟨_,exclude8_16 R step⟩,⟨_,exclude8_27 R step⟩,⟨_,exclude8_30 R step⟩,⟨_,exclude8_33 R step⟩,⟨_,exclude8_35 R step⟩,⟨_,exclude8_37 R step⟩,⟨_,exclude8_39 R step⟩,⟨_,exclude8_40 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_42 : R [2289,2128,1672,3976] := by
  exact step [2289,2128,1672,3976] 14468776
    #[(1384,.inr (0,2,[8])),(1704,.inr (1,5,[-8,0,0,8])),(1685,.inr (5,3,[8])),(2280,.inr (0,5,[-8,0,8,8])),(2261,.inl (1,16434824)),(2266,.inr (2,4,[8])),(808,.inr (2,5,[-8,0,8])),(789,.inr (0,5,[-8,0,8])),(794,.inr (0,3,[-8,0,8])),(803,.inr (3,1,[8])),(3688,.inl (0,14599816)),(3669,.inl (2,14599816)),(3674,.inr (0,1,[4,-4,4,8,-4])),(3683,.inr (6,7,[8,8])),(3660,.inr (4,7,[8])),(3560,.inr (1,5,[-8,0,0,0,8])),(3541,.inr (3,5,[-8,0,0,-8,8])),(3546,.inl (4,16434824)),(3555,.inr (0,1,[8,0,8,8,-8])),(3532,.inr (0,3,[8,0,8,8,-8])),(3577,.inr (1,6,[8])),(424,.inr (5,6,[8])),(405,.inl (3,14599816)),(410,.inr (0,1,[-4,-4,4])),(419,.inr (0,1,[-8,-8])),(396,.inr (2,6,[8,0,8])),(441,.inr (0,1,[-2,-4,4,4,-2])),(439,.inr (7,0,[8]))]
    [⟨_,exclude8_4 R step⟩,⟨_,exclude8_16 R step⟩,⟨_,exclude8_27 R step⟩,⟨_,exclude8_30 R step⟩,⟨_,exclude8_41 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_43 : R [2128,1672,3976] := by
  exact step [2128,1672,3976] 16303784
    #[(1384,.inr (0,2,[8])),(1704,.inr (1,5,[-8,0,8])),(1685,.inr (5,3,[8])),(2280,.inr (0,5,[-8,8,8])),(2261,.inl (1,16434824)),(2266,.inr (2,4,[8])),(808,.inr (2,5,[-8,8])),(789,.inr (0,5,[-8,8])),(794,.inr (0,3,[-8,8])),(803,.inr (3,1,[8])),(3176,.inl (0,16434824)),(3157,.inl (2,16434824)),(3162,.inr (0,6,[8,0,8])),(3171,.inl (5,16434824)),(3148,.inr (4,6,[8])),(4008,.inr (1,5,[-8,0,0,8])),(3989,.inr (3,5,[-8,0,-8,8])),(3994,.inl (4,16434824)),(4003,.inr (0,1,[8,8,8,-8])),(3980,.inr (0,3,[8,8,8,-8])),(4017,.inr (1,7,[8])),(488,.inr (5,7,[8])),(469,.inl (3,16434824)),(474,.inr (0,6,[-8,0,-8,8])),(483,.inr (0,7,[8,8,8])),(460,.inr (2,7,[8,8])),(497,.inr (0,6,[-4,0,0,4])),(510,.inr (6,0,[8]))]
    [⟨_,exclude8_4 R step⟩,⟨_,exclude8_16 R step⟩,⟨_,exclude8_27 R step⟩,⟨_,exclude8_30 R step⟩,⟨_,exclude8_41 R step⟩,⟨_,exclude8_42 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_44 : R [3994,3344,3920,1672,3976] := by
  exact step [3994,3344,3920,1672,3976] 13620488
    #[(2120,.inr (0,4,[8])),(1288,.inl (0,16096514)),(1313,.inr (1,2,[8])),(2696,.inl (0,13737794)),(2721,.inr (5,7,[-8,8,-8,0,8])),(2708,.inr (4,5,[8])),(3912,.inr (0,3,[-8,0,0,8,8])),(3937,.inr (0,7,[-8,8,-8,8,8])),(3924,.inr (0,4,[-8,8,0,8,8,-8])),(3946,.inr (2,7,[8])),(1992,.inr (0,5,[-8,0,0,8,8])),(2017,.inr (2,3,[8,-8,8,0,-8])),(2004,.inl (0,2280915)),(2026,.inl (0,2252243)),(2045,.inr (5,3,[8])),(3272,.inr (0,4,[-8,0,8,0,8])),(3297,.inr (0,4,[-4,4,4,0,8,-4])),(3284,.inl (0,2281363)),(3306,.inl (0,2252691)),(3325,.inl (0,2249982)),(3295,.inr (7,6,[8])),(392,.inr (1,6,[8])),(417,.inl (0,6999944)),(404,.inr (0,4,[-4,8,4,0,8,-8])),(426,.inr (2,3,[8,-16,0,8,-8,8])),(445,.inl (0,6967870)),(415,.inr (5,7,[-8,8,0,-8])),(435,.inr (3,0,[8]))]
    [⟨_,exclude8_43 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_45 : R [3344,3920,1672,3976] := by
  exact step [3344,3920,1672,3976] 14588056
    #[(1240,.inr (0,2,[8])),(2200,.inl (0,16039170)),(2195,.inr (3,4,[8])),(792,.inl (0,16434376)),(787,.inr (0,4,[8,0,0,8])),(802,.inr (2,1,[8])),(2648,.inl (0,16405704)),(2643,.inr (0,5,[8,0,0,8])),(2658,.inr (4,6,[8,0,-8,0,8])),(2636,.inr (4,5,[8])),(3928,.inr (2,3,[-8,0,8])),(3923,.inr (0,3,[-8,0,8])),(3938,.inr (0,4,[-8,0,8])),(3916,.inr (0,7,[-8,-8,8,0,8])),(3945,.inr (1,7,[8])),(3544,.inr (0,2,[8,0,0,8,-8])),(3539,.inl (1,16434824)),(3554,.inr (3,4,[-8,0,0,-8,8])),(3532,.inr (0,4,[-8,0,0,0,8])),(3561,.inr (0,5,[-8,0,0,0,8])),(3581,.inr (5,6,[8])),(408,.inr (3,6,[8])),(403,.inl (0,16038288)),(418,.inr (0,4,[-4,4])),(396,.inl (0,6999944)),(425,.inl (0,6971272)),(445,.inr (0,4,[-8,8,-8])),(439,.inr (7,0,[8]))]
    [⟨_,exclude8_43 R step⟩,⟨_,exclude8_44 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_46 : R [3994,3425,3344,1672,3976] := by
  exact step [3994,3425,3344,1672,3976] 12201672
    #[(1608,.inr (0,3,[8])),(3784,.inr (2,7,[8,0,0,0,-8])),(3801,.inr (1,7,[8])),(1480,.inr (0,4,[8,0,0,8,0,-8])),(1497,.inr (3,4,[8,-16,0,8,-16,8])),(1531,.inr (3,2,[8])),(2184,.inr (3,4,[8,0,0,0,-8])),(2201,.inl (0,16433235)),(2235,.inl (0,2280915)),(2199,.inr (7,4,[8])),(3336,.inr (0,3,[-8,0,0,8,8])),(3353,.inl (0,4445812)),(3387,.inl (0,2278647)),(3351,.inl (0,2279095)),(3362,.inr (2,6,[8])),(2952,.inr (0,4,[8,8,-8,0,8,-8])),(2969,.inr (3,4,[8,0,-8])),(3003,.inl (0,2249975)),(2967,.inl (0,2250423)),(2978,.inr (0,3,[8,0,-8,0,8])),(2996,.inr (4,5,[8])),(328,.inr (1,5,[8])),(345,.inl (0,16405697)),(379,.inr (3,4,[8,0,-8,0,0,8])),(343,.inr (0,6,[-8,-8,8,8,-8])),(354,.inr (2,7,[8,8,-8,0,8])),(372,.inr (2,5,[8,0,0,8])),(366,.inr (6,0,[8]))]
    [⟨_,exclude8_43 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_47 : R [3994,3344,1672,3976] := by
  exact step [3994,3344,1672,3976] 5961480
    #[(2120,.inr (0,4,[8])),(1800,.inr (0,6,[-8,0,8,8])),(1825,.inr (1,3,[8])),(3784,.inr (2,7,[8,0,0,-8])),(3809,.inr (2,3,[8,-8,8,-8])),(3804,.inr (4,7,[8])),(3016,.inr (5,6,[-8,0,0,0,8])),(3041,.inr (2,5,[8,-8,8,-8])),(3036,.inr (0,5,[8,0,8,8,-8])),(3067,.inr (3,5,[8])),(3400,.inr (5,7,[-8,0,0,0,8])),(3425,.inl (2,16434824)),(3420,.inl (2,16433690)),(3451,.inl (0,2249975)),(3439,.inr (7,6,[8])),(1416,.inr (2,7,[-8,0,0,0,8])),(1441,.inr (6,7,[-8,0,-8,0,8])),(1436,.inl (0,2281370)),(1467,.inr (2,7,[-4,-4,0,-8,8])),(1455,.inl (0,2250430)),(1461,.inr (5,2,[8])),(136,.inr (1,2,[8])),(161,.inl (0,16434824)),(156,.inl (0,16433690)),(187,.inl (0,13803202)),(175,.inl (1,16433690)),(181,.inr (4,5,[-8,0,-8])),(150,.inr (6,0,[8]))]
    [⟨_,exclude8_43 R step⟩,⟨_,exclude8_45 R step⟩,⟨_,exclude8_46 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_48 : R [2281,3344,1672,3976] := by
  exact step [2281,3344,1672,3976] 16390808
    #[(1240,.inr (0,2,[8])),(2712,.inr (3,4,[8,8,0,-8])),(2707,.inr (3,5,[8])),(856,.inl (0,16405704)),(851,.inr (0,5,[8,0,0,8])),(874,.inr (2,1,[8])),(2136,.inl (0,16434376)),(2131,.inr (0,4,[8,0,0,8])),(2154,.inr (0,1,[8,-8,0,8])),(2125,.inr (5,4,[8])),(3352,.inr (2,3,[-8,0,8])),(3347,.inr (0,3,[-8,0,8])),(3370,.inr (0,5,[-8,0,8])),(3341,.inr (2,7,[-8,8,0,-8,8])),(3361,.inr (1,6,[8])),(3992,.inr (0,2,[8,0,0,8,-8])),(3987,.inl (1,16434824)),(4010,.inr (1,4,[-8,8,0,-8,8])),(3981,.inr (0,5,[-8,0,0,0,8])),(4001,.inr (0,4,[-8,0,0,0,8])),(4020,.inr (4,7,[8])),(472,.inr (3,7,[8])),(467,.inr (0,5,[8,-8,8,16,-8])),(490,.inr (0,3,[8,-8,8,16,-8])),(461,.inl (0,6970824)),(481,.inl (0,6999496)),(500,.inr (2,7,[8,0,8])),(510,.inr (6,0,[8]))]
    [⟨_,exclude8_43 R step⟩,⟨_,exclude8_47 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_49 : R [2152,3952,3344,1672,3976] := by
  exact step [2152,3952,3344,1672,3976] 15362760
    #[(1608,.inr (0,3,[8])),(2760,.inl (0,16336712)),(2777,.inr (1,5,[8])),(3400,.inl (0,7064904)),(3417,.inr (2,3,[-8,-8,0,8])),(3435,.inr (3,6,[8])),(2440,.inl (0,7068929)),(2457,.inr (0,3,[-4,0,0,4,4])),(2475,.inr (0,3,[-6,4,-2,2,2,2])),(2485,.inr (5,4,[8])),(1288,.inl (0,16372993)),(1305,.inr (0,3,[-3,1,1,2,5,-1])),(1323,.inr (0,3,[-4,4,0,0,4])),(1333,.inr (1,4,[8,-8,0,8])),(1318,.inr (6,2,[8])),(3720,.inr (0,3,[-12,4,4,-4,8,8])),(3737,.inr (3,4,[8,0,0,8,0,-8])),(3755,.inr (0,3,[-8,8,0,-8,0,8])),(3765,.inr (0,6,[-8,8,0,-8,0,8])),(3750,.inr (0,3,[24,-8,-8,32,8,-16])),(3732,.inr (4,7,[8])),(456,.inr (1,7,[8])),(473,.inr (1,4,[8,0,0,8,8,-8])),(491,.inr (0,1,[-8,8,0,-8,-8,8])),(501,.inr (0,5,[-4,0,4])),(486,.inr (2,7,[8,0,0,8])),(468,.inr (2,3,[8,0,0,8,8,-8])),(506,.inr (2,0,[8]))]
    [⟨_,exclude8_43 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_50 : R [3952,3344,1672,3976] := by
  exact step [3952,3344,1672,3976] 12523728
    #[(1680,.inr (0,3,[8])),(2256,.inr (2,7,[8,0,-8,-8,8])),(2266,.inr (2,4,[8])),(784,.inl (0,16434824)),(794,.inr (0,4,[8,0,0,8])),(803,.inr (3,1,[8])),(3152,.inr (1,4,[-8,0,8])),(3162,.inr (0,6,[8,0,0,8])),(3171,.inr (0,6,[4,0,4,4])),(3148,.inr (4,6,[8])),(3984,.inr (0,3,[8,0,0,8,-8])),(3994,.inl (0,6967870)),(4003,.inl (0,9261630)),(3980,.inr (0,4,[-8,0,0,0,8])),(4017,.inr (1,7,[8])),(3024,.inl (1,16434824)),(3034,.inr (0,7,[-8,8,0,-8,8])),(3043,.inr (0,5,[8,0,8,8,-8])),(3020,.inr (2,5,[8,0,8,0,-8])),(3057,.inr (0,1,[-8,8])),(3070,.inr (6,5,[8])),(336,.inr (2,5,[8])),(346,.inr (0,7,[-4,4,0,-4,4])),(355,.inr (5,7,[-8,0,-8,-8,8])),(332,.inl (2,16434824)),(369,.inl (0,6971265)),(382,.inr (0,7,[-4,4])),(367,.inr (7,0,[8]))]
    [⟨_,exclude8_43 R step⟩,⟨_,exclude8_45 R step⟩,⟨_,exclude8_49 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_51 : R [3344,1672,3976] := by
  exact step [3344,1672,3976] 14588112
    #[(1680,.inr (0,3,[8])),(2256,.inr (2,7,[8,-8,-8,8])),(2266,.inr (2,4,[8])),(784,.inl (0,16434824)),(794,.inr (0,4,[8,0,8])),(803,.inr (3,1,[8])),(2640,.inl (0,13875792)),(2650,.inr (0,5,[8,0,8])),(2659,.inl (3,16434824)),(2636,.inr (4,5,[8])),(3920,.inl (1,16434824)),(3930,.inr (5,6,[-8,0,-8,8])),(3939,.inr (0,5,[8,8,8,-8])),(3916,.inr (2,5,[8,8,0,-8])),(3945,.inr (1,7,[8])),(3536,.inr (0,3,[8,0,8,-8])),(3546,.inl (2,16434824)),(3555,.inr (0,6,[8,8,8,-8])),(3532,.inr (0,4,[-8,0,0,8])),(3561,.inr (0,5,[-8,0,0,8])),(3581,.inr (5,6,[8])),(400,.inr (2,6,[8])),(410,.inr (0,7,[-8,0,-8,8])),(419,.inr (6,7,[-8,-8,-8,8])),(396,.inl (0,6999944)),(425,.inl (0,6971272)),(445,.inl (4,16434824)),(439,.inr (7,0,[8]))]
    [⟨_,exclude8_43 R step⟩,⟨_,exclude8_45 R step⟩,⟨_,exclude8_47 R step⟩,⟨_,exclude8_48 R step⟩,⟨_,exclude8_50 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_52 : R [3938,3994,3793,1672,3976] := by
  exact step [3938,3994,3793,1672,3976] 8026760
    #[(1096,.inr (0,2,[8])),(2696,.inl (1,14563969)),(2705,.inr (1,5,[8])),(3912,.inr (3,4,[8,-8,0,0,-8])),(3921,.inl (1,14569562)),(3946,.inr (2,7,[8])),(2504,.inr (4,6,[-8,0,0,0,0,8])),(2513,.inl (1,14598234)),(2538,.inr (0,2,[4,4,-4,-8,4,4])),(2557,.inr (5,4,[8])),(3336,.inr (2,5,[8,8,0,0,0,-8])),(3345,.inl (1,8150282)),(3370,.inr (0,6,[8,8,-8,-8,0,8])),(3389,.inr (2,6,[8,8])),(3367,.inr (7,6,[8])),(1928,.inr (2,6,[8,0,0,0,-8])),(1937,.inr (6,7,[-8,0,0,8])),(1962,.inl (0,2252691)),(1981,.inl (1,8920303)),(1959,.inl (0,2278654)),(1972,.inr (4,3,[8])),(200,.inr (1,3,[8])),(209,.inr (0,2,[-4,0,-4,0,0,4])),(234,.inl (0,16405011)),(253,.inl (1,9113839)),(231,.inl (1,14598675)),(244,.inl (1,16433683)),(222,.inr (6,0,[8]))]
    [⟨_,exclude8_43 R step⟩,⟨_,exclude8_51 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_53 : R [3426,3994,3793,1672,3976] := by
  exact step [3426,3994,3793,1672,3976] 12467336
    #[(1096,.inr (0,2,[8])),(3208,.inr (0,2,[-8,0,0,-8,8,8])),(3217,.inr (1,6,[8])),(1928,.inr (2,6,[8,0,0,0,-8])),(1937,.inl (2,14599816)),(1970,.inr (2,3,[8])),(2248,.inr (2,4,[8,0,0,0,-8])),(2257,.inl (0,16433242)),(2290,.inl (0,2281370)),(2270,.inr (6,4,[8])),(3848,.inr (2,5,[8,8,0,0,0,-8])),(3857,.inl (1,14598234)),(3890,.inl (0,2279102)),(3870,.inl (0,2278654)),(3875,.inr (3,7,[8])),(3016,.inr (5,6,[-8,0,0,0,0,8])),(3025,.inl (1,14569562)),(3058,.inl (0,2250430)),(3038,.inl (0,2249982)),(3043,.inr (2,6,[-4,4,0,0,-4,4])),(3068,.inr (4,5,[8])),(328,.inr (1,5,[8])),(337,.inl (1,8284689)),(370,.inl (1,2252698)),(350,.inl (1,2252691)),(355,.inr (0,6,[-4,4,0,-4,0,4])),(380,.inr (0,3,[-8,8,-8])),(367,.inr (7,0,[8]))]
    [⟨_,exclude8_43 R step⟩,⟨_,exclude8_51 R step⟩,⟨_,exclude8_52 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_54 : R [3452,3994,3793,1672,3976] := by
  exact step [3452,3994,3793,1672,3976] 8026760
    #[(1096,.inr (0,2,[8])),(2696,.inl (1,14563969)),(2705,.inr (1,5,[8])),(3912,.inr (5,6,[-8,0,0,0,0,8])),(3921,.inl (1,14569562)),(3946,.inr (2,7,[8])),(2504,.inr (4,6,[-8,0,0,0,0,8])),(2513,.inl (1,2636711)),(2538,.inl (2,16406152)),(2557,.inr (5,4,[8])),(3336,.inr (4,7,[-8,0,0,0,0,8])),(3345,.inl (1,16433242)),(3370,.inl (3,16406152)),(3389,.inr (4,5,[-4,4])),(3367,.inr (7,6,[8])),(1928,.inr (2,6,[8,0,0,0,-8])),(1937,.inr (4,5,[-8,8,0,8])),(1962,.inl (0,2252691)),(1981,.inl (0,2249982)),(1959,.inl (0,2278654)),(1972,.inr (4,3,[8])),(200,.inr (1,3,[8])),(209,.inr (0,2,[-4,0,-4,0,0,4])),(234,.inl (0,16405011)),(253,.inl (1,14570003)),(231,.inl (1,830375)),(244,.inl (1,16433683)),(222,.inr (6,0,[8]))]
    [⟨_,exclude8_43 R step⟩,⟨_,exclude8_51 R step⟩,⟨_,exclude8_52 R step⟩,⟨_,exclude8_53 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_55 : R [3994,3793,1672,3976] := by
  exact step [3994,3793,1672,3976] 8059016
    #[(1096,.inr (0,2,[8])),(2184,.inl (1,14596225)),(2193,.inr (1,4,[8])),(3848,.inr (4,6,[-8,0,0,0,8])),(3857,.inl (1,14598234)),(3874,.inr (2,7,[8])),(3016,.inr (5,6,[-8,0,0,0,8])),(3025,.inl (1,14569562)),(3042,.inl (2,16434824)),(3068,.inr (4,5,[8])),(3400,.inr (5,7,[-8,0,0,0,8])),(3409,.inl (1,16404570)),(3426,.inl (3,16434824)),(3452,.inl (4,16434824)),(3439,.inr (7,6,[8])),(1928,.inr (2,6,[8,0,0,-8])),(1937,.inr (6,7,[-8,0,8])),(1954,.inl (0,2281363)),(1980,.inl (0,2278654)),(1967,.inl (0,2249982)),(1973,.inr (5,3,[8])),(200,.inr (1,3,[8])),(209,.inr (0,2,[-4,-4,0,0,4])),(226,.inl (0,16433683)),(252,.inl (1,14598675)),(239,.inl (1,14570003)),(245,.inl (1,16405011)),(222,.inr (6,0,[8]))]
    [⟨_,exclude8_43 R step⟩,⟨_,exclude8_51 R step⟩,⟨_,exclude8_52 R step⟩,⟨_,exclude8_53 R step⟩,⟨_,exclude8_54 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_56 : R [3426,3994,1672,3976] := by
  exact step [3426,3994,1672,3976] 8284808
    #[(1096,.inr (0,2,[8])),(2696,.inr (3,5,[8,0,0,-8])),(2705,.inr (1,5,[8])),(3400,.inr (3,4,[8,-8,0,-8])),(3409,.inl (1,16404570)),(3434,.inr (2,6,[8])),(2440,.inr (4,7,[-8,0,0,0,8])),(2449,.inl (1,16433242)),(2474,.inr (2,6,[4,4])),(2485,.inr (5,4,[8])),(3848,.inr (2,5,[8,8,0,0,-8])),(3857,.inl (1,14598234)),(3882,.inr (2,3,[8,8,0,8,-8])),(3893,.inr (2,7,[8,8,-8,-8,8])),(3878,.inr (6,7,[8])),(1992,.inr (2,7,[8,0,0,-8])),(2001,.inl (2,16434824)),(2026,.inl (0,2252243)),(2037,.inl (0,2249975)),(2022,.inl (0,2278647)),(2044,.inr (4,3,[8])),(200,.inr (1,3,[8])),(209,.inr (0,2,[-4,0,0,4])),(234,.inl (0,16405011)),(245,.inl (1,16405011)),(230,.inl (1,16433683)),(252,.inl (1,14598675)),(223,.inr (7,0,[8]))]
    [⟨_,exclude8_43 R step⟩,⟨_,exclude8_51 R step⟩,⟨_,exclude8_55 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_57 : R [3956,3994,1672,3976] := by
  exact step [3956,3994,1672,3976] 16201864
    #[(1096,.inr (0,2,[8])),(2184,.inr (3,4,[8,0,8,0,-8])),(2193,.inr (1,4,[8])),(1800,.inr (2,4,[8,0,0,-8])),(1809,.inl (0,16433242)),(1826,.inr (2,3,[8])),(3272,.inr (2,6,[8,0,0,-8])),(3281,.inl (2,14599816)),(3298,.inl (0,2281363)),(3292,.inr (4,6,[8])),(2952,.inr (5,7,[-8,0,0,0,8])),(2961,.inl (1,16404570)),(2978,.inl (3,16434824)),(2972,.inl (3,16434376)),(2995,.inr (3,5,[8])),(3912,.inr (4,7,[-8,8,0,0,8])),(3921,.inl (1,2636207)),(3938,.inl (3,14599816)),(3932,.inl (3,14599368)),(3955,.inl (0,2249982)),(3950,.inr (6,7,[8])),(456,.inr (1,7,[8])),(465,.inl (2,16433235)),(482,.inl (1,6996535)),(476,.inl (1,5161527)),(499,.inl (2,6999489)),(494,.inl (0,6967863)),(509,.inr (5,0,[8]))]
    [⟨_,exclude8_43 R step⟩,⟨_,exclude8_51 R step⟩,⟨_,exclude8_55 R step⟩,⟨_,exclude8_56 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_58 : R [3994,1672,3976] := by
  exact step [3994,1672,3976] 8317064
    #[(1096,.inr (0,2,[8])),(2184,.inr (3,4,[8,8,0,-8])),(2193,.inr (1,4,[8])),(3336,.inr (4,7,[-8,0,0,8])),(3345,.inl (1,16433242)),(3362,.inr (2,6,[8])),(2952,.inr (5,7,[-8,0,0,8])),(2961,.inl (1,16404570)),(2978,.inl (3,16434824)),(2996,.inr (4,5,[8])),(3912,.inr (5,6,[-8,0,0,8])),(3921,.inl (1,14569562)),(3938,.inl (3,14599816)),(3956,.inl (4,16434824)),(3950,.inr (6,7,[8])),(1992,.inr (2,7,[8,0,-8])),(2001,.inl (2,16434824)),(2018,.inl (0,2280915)),(2036,.inl (0,2278647)),(2030,.inl (0,2249975)),(2045,.inr (5,3,[8])),(200,.inr (1,3,[8])),(209,.inr (0,2,[-4,0,4])),(226,.inl (0,16433683)),(244,.inl (1,16433683)),(238,.inl (1,16405011)),(253,.inl (1,14570003)),(223,.inr (7,0,[8]))]
    [⟨_,exclude8_43 R step⟩,⟨_,exclude8_51 R step⟩,⟨_,exclude8_55 R step⟩,⟨_,exclude8_56 R step⟩,⟨_,exclude8_57 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_59 : R [3452,3937,1672,3976] := by
  exact step [3452,3937,1672,3976] 10212048
    #[(1680,.inr (0,3,[8])),(720,.inr (0,3,[4,0,0,4])),(730,.inr (2,1,[8])),(2640,.inl (0,16406152)),(2650,.inr (0,5,[8,0,0,8])),(2635,.inr (3,5,[8])),(3920,.inl (0,4317999)),(3930,.inl (0,6841135)),(3915,.inl (1,14570689)),(3945,.inr (1,7,[8])),(3536,.inr (0,3,[8,0,0,8,-8])),(3546,.inl (2,16434824)),(3531,.inr (0,3,[-8,0,0,0,8])),(3561,.inr (0,5,[-8,0,0,0,8])),(3581,.inr (5,6,[8])),(2448,.inl (1,16434824)),(2458,.inr (1,5,[8,0,8,8,-8])),(2443,.inl (1,16434369)),(2473,.inr (0,1,[-8,0,-8,0,8])),(2493,.inr (0,1,[-12,4,-16,0,8])),(2487,.inr (7,4,[8])),(272,.inr (2,4,[8])),(282,.inr (1,4,[8,0,0,8])),(267,.inl (0,16434369)),(297,.inr (0,1,[-6,-2,-4,0,2])),(317,.inr (0,1,[-8,0,-8])),(311,.inr (1,4,[8,0,0,0,8])),(294,.inr (6,0,[8]))]
    [⟨_,exclude8_43 R step⟩,⟨_,exclude8_51 R step⟩,⟨_,exclude8_58 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_60 : R [3937,1672,3976] := by
  exact step [3937,1672,3976] 12305104
    #[(1680,.inr (0,3,[8])),(720,.inr (0,3,[4,0,4])),(730,.inr (2,1,[8])),(2128,.inl (1,12444705)),(2138,.inr (0,4,[8,0,8])),(2123,.inr (3,4,[8])),(3856,.inl (1,14599816)),(3866,.inr (4,6,[-8,0,-8,8])),(3851,.inl (1,14599361)),(3873,.inr (1,7,[8])),(3536,.inr (0,3,[8,0,8,-8])),(3546,.inl (2,16434824)),(3531,.inr (0,3,[-8,0,0,8])),(3553,.inr (0,4,[-8,0,0,8])),(3580,.inr (4,6,[8])),(2960,.inl (1,16406152)),(2970,.inr (5,7,[-8,0,-8,8])),(2955,.inl (1,16405697)),(2977,.inr (6,7,[-8,8])),(3004,.inl (3,16434824)),(2999,.inr (7,5,[8])),(336,.inr (2,5,[8])),(346,.inr (1,5,[8,0,8])),(331,.inl (0,16405697)),(353,.inr (0,7,[-8,8])),(380,.inr (6,7,[-8,8,0,-8])),(375,.inr (1,5,[8,0,0,8])),(366,.inr (6,0,[8]))]
    [⟨_,exclude8_43 R step⟩,⟨_,exclude8_51 R step⟩,⟨_,exclude8_58 R step⟩,⟨_,exclude8_59 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_61 : R [2152,1672,3976] := by
  exact step [2152,1672,3976] 10441424
    #[(1680,.inr (0,3,[8])),(720,.inr (0,3,[4,0,4])),(730,.inr (2,1,[8])),(2640,.inl (0,16406152)),(2650,.inr (0,5,[8,0,8])),(2635,.inr (3,5,[8])),(3408,.inl (1,16406152)),(3418,.inr (5,7,[-8,0,-8,8])),(3403,.inl (1,16405697)),(3433,.inr (1,6,[8])),(3984,.inr (0,3,[8,0,8,-8])),(3994,.inl (2,16434824)),(3979,.inr (0,3,[-8,0,0,8])),(4009,.inr (0,5,[-8,0,0,8])),(4021,.inr (5,7,[8])),(2512,.inl (1,14599816)),(2522,.inr (4,6,[-8,0,-8,8])),(2507,.inl (1,14599361)),(2537,.inl (3,16406152)),(2549,.inr (0,6,[-4,4,0,4])),(2558,.inr (6,4,[8])),(272,.inr (2,4,[8])),(282,.inr (1,4,[8,0,8])),(267,.inl (0,16434369)),(297,.inr (0,1,[-4,4])),(309,.inl (3,14599809)),(318,.inr (1,4,[8,0,0,8])),(295,.inr (7,0,[8]))]
    [⟨_,exclude8_43 R step⟩,⟨_,exclude8_51 R step⟩,⟨_,exclude8_58 R step⟩,⟨_,exclude8_60 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_62 : R [3956,1672,3976] := by
  exact step [3956,1672,3976] 12305104
    #[(1680,.inr (0,3,[8])),(720,.inr (0,3,[4,0,4])),(730,.inr (2,1,[8])),(2128,.inl (0,16434824)),(2138,.inr (0,4,[8,0,8])),(2123,.inr (3,4,[8])),(3856,.inl (1,14599816)),(3866,.inr (4,6,[-8,0,-8,8])),(3851,.inl (1,14599361)),(3873,.inr (1,7,[8])),(3536,.inr (0,3,[8,0,8,-8])),(3546,.inl (3,6967870)),(3531,.inr (0,3,[-8,0,0,8])),(3553,.inr (0,4,[-8,0,0,8])),(3580,.inr (4,6,[8])),(2960,.inl (1,16406152)),(2970,.inr (5,7,[-8,0,-8,8])),(2955,.inl (1,16405697)),(2977,.inl (2,14599816)),(3004,.inr (4,5,[4,4])),(2999,.inr (7,5,[8])),(336,.inr (2,5,[8])),(346,.inr (1,5,[8,0,8])),(331,.inl (0,16405697)),(353,.inl (3,16434824)),(380,.inl (2,16406145)),(375,.inr (1,5,[8,0,0,8])),(366,.inr (6,0,[8]))]
    [⟨_,exclude8_43 R step⟩,⟨_,exclude8_51 R step⟩,⟨_,exclude8_60 R step⟩,⟨_,exclude8_61 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_63 : R [1672,3976] := by
  exact step [1672,3976] 12534480
    #[(1680,.inr (0,3,[8])),(720,.inr (0,3,[4,4])),(730,.inr (2,1,[8])),(2128,.inl (0,16434824)),(2138,.inr (0,4,[8,8])),(2123,.inr (3,4,[8])),(3344,.inl (1,16434824)),(3354,.inr (4,7,[-8,-8,8])),(3339,.inl (1,16434369)),(3361,.inr (1,6,[8])),(3984,.inr (0,3,[8,8,-8])),(3994,.inl (2,16434824)),(3979,.inr (0,3,[-8,0,8])),(4001,.inr (0,4,[-8,0,8])),(4020,.inr (4,7,[8])),(3024,.inl (1,14571144)),(3034,.inr (5,6,[-8,-8,8])),(3019,.inl (1,14570689)),(3041,.inl (3,16434824)),(3060,.inl (5,16434824)),(3070,.inr (6,5,[8])),(336,.inr (2,5,[8])),(346,.inr (1,5,[8,8])),(331,.inl (0,16405697)),(353,.inl (4,16434824)),(372,.inl (3,14571137)),(382,.inr (1,5,[8,0,8])),(367,.inr (7,0,[8]))]
    [⟨_,exclude8_43 R step⟩,⟨_,exclude8_51 R step⟩,⟨_,exclude8_58 R step⟩,⟨_,exclude8_60 R step⟩,⟨_,exclude8_61 R step⟩,⟨_,exclude8_62 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_64 : R [2721,3353,3696,1672] := by
  exact step [2721,3353,3696,1672] 10049480
    #[(3656,.inr (0,7,[8])),(1992,.inr (2,7,[8,0,0,0,-8])),(2041,.inr (1,3,[8])),(2760,.inr (2,5,[8,0,0,0,-8])),(2809,.inl (0,11414585)),(2783,.inr (7,5,[8])),(1352,.inr (0,4,[8,-8])),(1401,.inl (0,11156537)),(1375,.inl (0,15665258)),(1387,.inr (3,2,[8])),(3208,.inr (1,4,[-8,0,8,0,8])),(3257,.inr (0,2,[8,0,0,8])),(3231,.inr (0,2,[4,0,0,4,4])),(3243,.inr (1,5,[-4,4,4])),(3221,.inr (5,6,[8])),(2440,.inl (0,13883016)),(2489,.inr (0,4,[8,0,0,8])),(2463,.inr (1,7,[-8,0,8])),(2475,.inr (1,5,[-8,0,8])),(2453,.inl (0,11241076)),(2482,.inr (2,4,[8])),(264,.inr (1,4,[8])),(313,.inr (4,6,[-8,0,0,-8])),(287,.inr (0,7,[-4,0,4,4])),(299,.inr (0,3,[-4,-4,0,0,4])),(277,.inr (0,1,[-8,-8])),(306,.inr (1,4,[4,0,4,0,4])),(294,.inr (6,0,[8]))]
    [⟨_,exclude8_63 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_65 : R [3890,2721,2297,3353,1672] := by
  exact step [3890,2721,2297,3353,1672] 12438664
    #[(1096,.inr (0,2,[8])),(3208,.inl (0,15905330)),(3217,.inr (1,6,[8])),(2440,.inl (0,13883016)),(2449,.inr (2,3,[8,0,0,0,-8])),(2482,.inr (2,4,[8])),(1800,.inr (0,3,[12,-4,0,-4,-4,-4])),(1809,.inr (2,7,[8,0,0,-8])),(1842,.inl (0,13274723)),(1830,.inr (6,3,[8])),(3784,.inr (2,7,[8,0,0,0,0,-8])),(3793,.inr (1,6,[4,-4,0,0,4])),(3826,.inr (1,6,[8,-8,0,0,8])),(3814,.inr (1,7,[8,0,0,0,8])),(3804,.inr (4,7,[8])),(3016,.inl (0,16205448)),(3025,.inr (2,6,[8,-8,-8])),(3058,.inr (0,3,[8,-8,-8,0,0,8])),(3046,.inl (0,16057972)),(3036,.inr (0,3,[12,-4,-12,8,-4,8])),(3067,.inr (3,5,[8])),(328,.inr (1,5,[8])),(337,.inr (2,7,[8,0,-8,-8,0,8])),(370,.inl (0,15833650)),(358,.inl (0,6793780)),(348,.inl (0,15149603)),(379,.inr (0,2,[8,0,-8,-8,0,16])),(367,.inr (7,0,[8]))]
    [⟨_,exclude8_63 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_66 : R [2721,2297,3353,1672] := by
  exact step [2721,2297,3353,1672] 10431176
    #[(1608,.inr (0,3,[8])),(2760,.inr (2,5,[8,0,0,0,-8])),(2777,.inr (1,5,[8])),(1352,.inr (0,4,[8,-8])),(1369,.inl (0,13863577)),(1387,.inr (3,2,[8])),(3208,.inr (1,4,[-8,0,0,8,8])),(3225,.inr (0,7,[-8,0,-8,8,8])),(3243,.inr (0,7,[-4,-4,-8,4,8])),(3221,.inr (5,6,[8])),(3976,.inl (0,16434824)),(3993,.inr (0,2,[-8,0,-8,8,8])),(4011,.inr (0,4,[-8,-8,-8,8,8])),(3989,.inl (0,16353386)),(4018,.inr (2,7,[8])),(2504,.inl (0,15947400)),(2521,.inr (1,4,[4,0,4])),(2539,.inr (0,6,[-8,-8,-8,8,8])),(2517,.inr (1,7,[8,8])),(2546,.inl (1,16434824)),(2558,.inr (6,4,[8])),(264,.inr (1,4,[8])),(281,.inr (0,6,[-8,0,0,8])),(299,.inr (0,3,[-4,-4,0,0,4])),(277,.inr (0,1,[-8,-8])),(306,.inr (1,4,[4,0,0,4,4])),(318,.inr (2,6,[-8,0,8,0,-8])),(295,.inr (7,0,[8]))]
    [⟨_,exclude8_63 R step⟩,⟨_,exclude8_65 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_67 : R [2721,3353,2680,2280,1672] := by
  exact step [2721,3353,2680,2280,1672] 15423240
    #[(2120,.inr (0,4,[8])),(1800,.inr (1,5,[8,0,0,0,-8])),(1825,.inr (1,3,[8])),(2760,.inr (2,5,[8,0,0,0,0,-8])),(2785,.inr (2,3,[8,0,0,0,8,-8])),(2780,.inr (4,5,[8])),(3400,.inl (0,14141064)),(3425,.inr (2,6,[8,0,0,0,8,-8])),(3420,.inr (0,6,[8,-8,0,0,0,8])),(3435,.inr (3,6,[8])),(1416,.inr (1,4,[-8,0,8,0,0,8])),(1441,.inr (5,6,[8,-8])),(1436,.inl (0,13343267)),(1451,.inr (1,5,[-4,0,4,0,-4,4])),(1461,.inr (5,2,[8])),(3720,.inr (3,7,[8,0,0,0,0,-8])),(3745,.inr (0,1,[8,-8,0,8])),(3740,.inl (0,15407651)),(3755,.inr (0,2,[4,0,0,4,0,4])),(3765,.inl (1,14517034)),(3734,.inr (6,7,[8])),(456,.inr (1,7,[8])),(481,.inl (0,11222561)),(476,.inl (0,9382520)),(491,.inr (0,2,[8,-8,0,8,-8,16])),(501,.inr (1,6,[-8,8,0,-8,8,-8])),(470,.inl (0,13253240)),(506,.inr (2,0,[8]))]
    [⟨_,exclude8_63 R step⟩,⟨_,exclude8_64 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_68 : R [2721,3353,2680,1672] := by
  exact step [2721,3353,2680,1672] 15156904
    #[(1384,.inr (0,2,[8])),(1704,.inr (1,5,[-8,0,0,0,8])),(1685,.inr (5,3,[8])),(2280,.inl (2,16434824)),(2261,.inr (0,2,[-8,-8,0,0,8])),(2266,.inr (2,4,[8])),(3368,.inl (0,6793780)),(3349,.inl (0,11241076)),(3354,.inl (0,13881882)),(3363,.inr (3,6,[8])),(936,.inl (1,14518924)),(917,.inr (4,6,[8,8])),(922,.inr (0,6,[8,0,0,0,8])),(931,.inr (1,4,[-4,0,4])),(948,.inr (4,1,[8])),(3688,.inr (0,1,[4,0,0,4])),(3669,.inr (4,7,[8,8])),(3674,.inr (0,7,[8,0,0,0,8])),(3683,.inl (1,16434824)),(3700,.inr (3,7,[8,0,8])),(3662,.inr (6,7,[8])),(488,.inr (5,7,[8])),(469,.inl (0,8863274)),(474,.inl (0,7031416)),(483,.inl (0,9382520)),(500,.inl (0,6729268)),(462,.inr (5,6,[-8,0,0,-8])),(505,.inr (1,0,[8]))]
    [⟨_,exclude8_63 R step⟩,⟨_,exclude8_66 R step⟩,⟨_,exclude8_67 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_69 : R [2721,3353,1672] := by
  exact step [2721,3353,1672] 15116080
    #[(2480,.inr (0,4,[8])),(1840,.inr (5,6,[-8,-8,0,8])),(1830,.inr (6,3,[8])),(1264,.inr (1,6,[-8,0,0,8])),(1254,.inl (0,13881882)),(1244,.inr (4,2,[8])),(2736,.inl (0,8895530)),(2726,.inl (0,11241076)),(2716,.inr (0,2,[8,-8,0,8])),(2707,.inr (3,5,[8])),(880,.inr (0,4,[4,-4,4,4])),(870,.inr (0,4,[8,-8,8,8])),(860,.inr (0,1,[8,-8,0,8])),(851,.inr (0,5,[8,0,0,8])),(874,.inr (2,1,[8])),(3696,.inl (1,16434824)),(3686,.inr (3,7,[8,0,8])),(3676,.inl (2,16434824)),(3667,.inr (0,7,[8,0,0,8])),(3690,.inr (4,7,[8,8])),(3661,.inr (5,7,[8])),(496,.inr (6,7,[8])),(486,.inl (0,6729268)),(476,.inr (5,7,[8,-8,0,8])),(467,.inr (1,7,[8,0,0,8])),(490,.inl (0,8863274)),(461,.inl (3,16434824)),(505,.inr (1,0,[8]))]
    [⟨_,exclude8_63 R step⟩,⟨_,exclude8_64 R step⟩,⟨_,exclude8_66 R step⟩,⟨_,exclude8_68 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_70 : R [2721,3737,3384,1672] := by
  exact step [2721,3737,3384,1672] 13759816
    #[(2632,.inr (0,5,[8])),(1352,.inr (0,4,[8,-8])),(1385,.inr (1,2,[8])),(3720,.inr (0,3,[8,0,-8])),(3753,.inr (0,4,[-8,-8,8,0,8])),(3733,.inr (5,7,[8])),(1992,.inr (2,7,[8,0,0,0,-8])),(2025,.inr (1,6,[8,8,0,8,-8])),(2005,.inl (0,15665258)),(2042,.inr (2,3,[8])),(2248,.inr (1,5,[8,8,0,0,-8])),(2281,.inr (0,1,[-8,-8,0,0,8])),(2261,.inr (0,2,[-8,-8,0,0,8])),(2298,.inr (1,4,[8,0,8])),(2271,.inr (7,4,[8])),(3336,.inl (0,13883016)),(3369,.inl (0,10858036)),(3349,.inl (0,11116084)),(3386,.inl (0,13796986)),(3359,.inr (0,3,[-8,0,0,8])),(3363,.inr (3,6,[8])),(392,.inr (1,6,[8])),(425,.inl (1,16353932)),(405,.inl (0,8895530)),(442,.inl (0,6736954)),(415,.inr (0,5,[-8,8,0,8,-8])),(419,.inr (5,6,[8,-8,0,0,8])),(436,.inr (4,0,[8]))]
    [⟨_,exclude8_63 R step⟩,⟨_,exclude8_69 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_71 : R [2721,3737,1672] := by
  exact step [2721,3737,1672] 16394952
    #[(1608,.inr (0,3,[8])),(2760,.inr (2,5,[8,0,0,-8])),(2777,.inr (1,5,[8])),(1352,.inr (0,4,[8,-8])),(1369,.inr (3,4,[8,-8])),(1387,.inr (3,2,[8])),(2184,.inr (3,4,[8,0,0,-8])),(2201,.inr (4,7,[-8,0,8])),(2219,.inr (2,7,[-8,-8,8])),(2197,.inr (5,4,[8])),(3336,.inl (0,13883016)),(3353,.inl (0,13799065)),(3371,.inr (6,7,[-8,-8,8])),(3349,.inr (1,6,[8,8])),(3362,.inr (2,6,[8])),(3976,.inl (0,16434824)),(3993,.inr (2,6,[8,0,-8])),(4011,.inr (4,6,[8,8,-8])),(3989,.inl (0,16353386)),(4002,.inl (1,1701973)),(4020,.inr (4,7,[8])),(456,.inr (1,7,[8])),(473,.inr (0,2,[-8,0,8])),(491,.inr (0,4,[-8,-8,8])),(469,.inl (0,8863274)),(482,.inl (1,12712021)),(500,.inl (2,16434824)),(510,.inr (6,0,[8]))]
    [⟨_,exclude8_63 R step⟩,⟨_,exclude8_69 R step⟩,⟨_,exclude8_70 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_72 : R [3891,3826,2721,1672] := by
  exact step [3891,3826,2721,1672] 5961928
    #[(1608,.inr (0,3,[8])),(2248,.inr (1,5,[8,0,0,8,-8])),(2265,.inr (1,4,[8])),(3848,.inl (0,13541948)),(3865,.inl (1,14599816)),(3875,.inr (3,7,[8])),(3016,.inl (0,16205448)),(3033,.inr (2,6,[8,-8,0,-8])),(3043,.inr (0,7,[8,0,0,-8,8])),(3068,.inr (4,5,[8])),(3400,.inl (0,14141064)),(3417,.inl (1,8557983)),(3427,.inr (0,6,[8,0,0,-8,8])),(3452,.inr (0,4,[8,8,0,-8,8])),(3439,.inr (7,6,[8])),(1416,.inl (0,15647282)),(1433,.inl (2,14599816)),(1443,.inr (4,7,[8,0,8])),(1468,.inr (1,5,[-16,-8,-8,8])),(1455,.inr (0,4,[-8,0,-8,-8,8])),(1461,.inr (5,2,[8])),(136,.inr (1,2,[8])),(153,.inr (0,3,[-4,0,0,0,4])),(163,.inr (2,5,[-8,0,0,8,-8])),(188,.inl (0,13538364)),(175,.inl (1,8816598)),(181,.inl (1,16404563)),(150,.inr (6,0,[8]))]
    [⟨_,exclude8_63 R step⟩,⟨_,exclude8_69 R step⟩,⟨_,exclude8_71 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_73 : R [3891,2721,3240,1672] := by
  exact step [3891,2721,3240,1672] 11431560
    #[(1096,.inr (0,2,[8])),(3720,.inr (2,3,[8,-8,-8,-8])),(3729,.inr (1,7,[8])),(3528,.inl (0,16434824)),(3537,.inl (1,10412563)),(3578,.inr (2,6,[8])),(2440,.inl (0,13883016)),(2449,.inl (1,15917587)),(2490,.inl (1,6348055)),(2487,.inr (7,4,[8])),(1800,.inr (1,5,[8,0,8,0,-8])),(1809,.inr (1,6,[8,0,8,8,-8])),(1850,.inr (3,4,[8,8,8,8,-8])),(1847,.inr (2,3,[-4,-4,-8,-8,8])),(1830,.inr (6,3,[8])),(2760,.inl (1,16392299)),(2769,.inr (2,6,[8,0,0,8,-8])),(2810,.inr (0,4,[8,8,0,8])),(2807,.inr (1,7,[-8,0,0,-8,8])),(2790,.inr (1,4,[-8,0,0,-8,8])),(2780,.inr (4,5,[8])),(328,.inr (1,5,[8])),(337,.inr (1,6,[8,0,0,8])),(378,.inr (3,4,[8,8,0,8])),(375,.inr (2,3,[-4,-4,-4,-8,4])),(358,.inr (1,5,[-8,0,8,-8])),(348,.inl (0,9411752)),(363,.inr (3,0,[8]))]
    [⟨_,exclude8_63 R step⟩,⟨_,exclude8_69 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_74 : R [3891,2721,1672] := by
  exact step [3891,2721,1672] 11226824
    #[(1608,.inr (0,3,[8])),(3784,.inr (2,7,[8,0,0,-8])),(3801,.inr (1,7,[8])),(2504,.inl (0,13541948)),(2521,.inl (1,14599816)),(2555,.inr (3,4,[8])),(3336,.inl (0,13883016)),(3353,.inl (1,16434824)),(3387,.inr (3,4,[4,4])),(3367,.inr (7,6,[8])),(1416,.inr (3,6,[8,0,0,-8])),(1433,.inl (2,14599816)),(1467,.inl (3,16434824)),(1447,.inr (2,3,[-8,-8])),(1460,.inr (4,2,[8])),(2696,.inr (0,4,[8,0,-8])),(2713,.inr (3,4,[8,0,-8])),(2747,.inl (0,15665258)),(2727,.inl (0,13404860)),(2740,.inr (1,6,[-8,0,8])),(2710,.inr (6,5,[8])),(328,.inr (1,5,[8])),(345,.inr (1,4,[8,0,-8,8])),(379,.inr (4,7,[-8,0,8,-8])),(359,.inl (0,13441596)),(372,.inr (3,6,[-8,0,8,-8])),(342,.inl (4,16434824)),(362,.inr (2,0,[8]))]
    [⟨_,exclude8_63 R step⟩,⟨_,exclude8_69 R step⟩,⟨_,exclude8_71 R step⟩,⟨_,exclude8_72 R step⟩,⟨_,exclude8_73 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_75 : R [3322,2721,1672] := by
  exact step [3322,2721,1672] 15319976
    #[(3432,.inr (0,6,[8])),(936,.inl (2,15608936)),(949,.inr (5,1,[8])),(2152,.inr (0,2,[8,0,8])),(2165,.inr (2,6,[-8,0,-8])),(2126,.inr (6,4,[8])),(1832,.inl (2,16295720)),(1845,.inr (0,6,[-8,0,-8,8])),(1806,.inl (1,12332124)),(1825,.inr (1,3,[8])),(1256,.inr (1,5,[-8,0,0,8])),(1269,.inl (0,14139930)),(1230,.inr (0,6,[-8,0,0,8])),(1249,.inr (0,4,[-8,0,0,8])),(1244,.inr (4,2,[8])),(3752,.inl (0,13507130)),(3765,.inr (0,4,[-8,-8,-8,8])),(3726,.inr (0,2,[-8,-8,0,8])),(3745,.inl (0,13535354)),(3740,.inr (4,6,[8,8])),(3731,.inr (3,7,[8])),(488,.inr (5,7,[8])),(501,.inl (2,14569555)),(462,.inl (2,11641784)),(481,.inl (0,11222561)),(476,.inl (2,10955000)),(467,.inr (1,7,[8,0,0,8])),(506,.inr (2,0,[8]))]
    [⟨_,exclude8_63 R step⟩,⟨_,exclude8_69 R step⟩,⟨_,exclude8_74 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_76 : R [3386,2721,1672] := by
  exact step [3386,2721,1672] 15624840
    #[(1096,.inr (0,2,[8])),(2696,.inr (0,4,[8,0,-8])),(2705,.inr (1,5,[8])),(3400,.inl (0,14141064)),(3409,.inl (4,6537909)),(3434,.inr (2,6,[8])),(2440,.inl (0,15381044)),(2449,.inr (1,7,[8,-8])),(2474,.inr (1,6,[8,0,8])),(2485,.inr (5,4,[8])),(1800,.inl (4,6517525)),(1809,.inl (2,10740387)),(1834,.inr (0,2,[-8,0,-8,8])),(1845,.inr (0,6,[-8,0,-8,8])),(1830,.inr (6,3,[8])),(3784,.inl (3,6517525)),(3793,.inl (1,1012501)),(3818,.inl (0,15665258)),(3829,.inr (0,2,[-8,-8,-8,8])),(3814,.inl (3,14599816)),(3804,.inr (4,7,[8])),(456,.inr (1,7,[8])),(465,.inl (1,6517525)),(490,.inl (0,8863274)),(501,.inl (3,14569555)),(486,.inr (0,2,[-8,-8])),(476,.inr (1,6,[8,8,0,8])),(507,.inr (3,0,[8]))]
    [⟨_,exclude8_63 R step⟩,⟨_,exclude8_69 R step⟩,⟨_,exclude8_71 R step⟩,⟨_,exclude8_74 R step⟩,⟨_,exclude8_75 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_77 : R [2721,3752,1672] := by
  exact step [2721,3752,1672] 11226824
    #[(1608,.inr (0,3,[8])),(3784,.inr (2,7,[8,0,0,-8])),(3801,.inr (1,7,[8])),(2504,.inl (0,15947400)),(2521,.inl (1,14599816)),(2555,.inr (3,4,[8])),(3336,.inl (0,13883016)),(3353,.inl (1,16434824)),(3387,.inl (2,14599816)),(3367,.inr (7,6,[8])),(1416,.inr (3,6,[8,0,0,-8])),(1433,.inl (3,14891660)),(1467,.inl (3,14599816)),(1447,.inl (1,6348566)),(1460,.inr (4,2,[8])),(2696,.inr (0,4,[8,-8])),(2713,.inr (3,4,[8,-8])),(2747,.inl (0,15665258)),(2727,.inr (1,7,[-8,8])),(2740,.inr (1,6,[-8,8])),(2710,.inr (6,5,[8])),(328,.inr (1,5,[8])),(345,.inl (0,15418984)),(379,.inr (2,3,[-8,0,-8])),(359,.inr (1,5,[-8,8,-8])),(372,.inl (0,13737640)),(342,.inr (6,7,[8,0,8])),(362,.inr (2,0,[8]))]
    [⟨_,exclude8_63 R step⟩,⟨_,exclude8_69 R step⟩,⟨_,exclude8_74 R step⟩,⟨_,exclude8_75 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_78 : R [2721,1672] := by
  exact step [2721,1672] 11259080
    #[(1608,.inr (0,3,[8])),(3272,.inr (2,6,[8,0,-8])),(3289,.inr (1,6,[8])),(2440,.inl (0,13883016)),(2457,.inl (1,16434824)),(2483,.inr (3,4,[8])),(3848,.inl (0,15947400)),(3865,.inl (1,14599816)),(3891,.inl (3,16434824)),(3878,.inr (6,7,[8])),(1480,.inr (3,7,[8,0,-8])),(1497,.inl (2,16434824)),(1523,.inl (4,16434824)),(1510,.inl (5,16434824)),(1532,.inr (4,2,[8])),(2696,.inr (0,4,[8,-8])),(2713,.inr (3,4,[8,-8])),(2739,.inl (0,13600874)),(2726,.inr (1,6,[-8,8])),(2748,.inr (1,7,[-8,8])),(2711,.inr (7,5,[8])),(328,.inr (1,5,[8])),(345,.inr (1,4,[8,-8,8])),(371,.inr (4,6,[-8,8,-8])),(358,.inr (3,6,[-8,8,-8])),(380,.inr (3,7,[-8,8,-8])),(343,.inl (6,16434824)),(362,.inr (2,0,[8]))]
    [⟨_,exclude8_63 R step⟩,⟨_,exclude8_69 R step⟩,⟨_,exclude8_71 R step⟩,⟨_,exclude8_74 R step⟩,⟨_,exclude8_75 R step⟩,⟨_,exclude8_76 R step⟩,⟨_,exclude8_77 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_79 : R [3826,4001,1672] := by
  exact step [3826,4001,1672] 16431240
    #[(1096,.inr (0,2,[8])),(2184,.inr (3,4,[8,0,0,-8])),(2193,.inr (1,4,[8])),(1800,.inr (2,4,[8,0,0,-8])),(1809,.inl (1,10741969)),(1826,.inr (2,3,[8])),(2760,.inr (2,5,[8,0,0,-8])),(2769,.inl (1,8645329)),(2786,.inl (1,2353876)),(2780,.inr (4,5,[8])),(3400,.inl (1,7064456)),(3409,.inl (1,6540170)),(3426,.inl (1,6467489)),(3420,.inl (1,2252530)),(3435,.inr (3,6,[8])),(3976,.inl (0,16434824)),(3985,.inr (2,4,[8,0,-8])),(4002,.inr (0,3,[8,0,-8,8])),(3996,.inr (0,2,[8,0,-8,8])),(4011,.inl (0,11339902)),(4021,.inr (5,7,[8])),(456,.inr (1,7,[8])),(465,.inl (1,11743928)),(482,.inl (1,10959032)),(476,.inl (1,11069240)),(491,.inl (1,13825217)),(501,.inl (1,8731576)),(510,.inr (6,0,[8]))]
    [⟨_,exclude8_63 R step⟩,⟨_,exclude8_78 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_80 : R [4001,1672] := by
  exact step [4001,1672] 15673672
    #[(2632,.inr (0,5,[8])),(2376,.inl (0,11789960)),(2409,.inr (1,4,[8])),(1288,.inr (3,4,[8,0,-8])),(1321,.inl (1,16406152)),(1317,.inr (5,2,[8])),(3208,.inl (1,11519368)),(3241,.inl (1,6453874)),(3237,.inl (1,6381473)),(3220,.inr (4,6,[8])),(1928,.inl (1,11257736)),(1961,.inl (1,4356723)),(1957,.inl (1,4317089)),(1940,.inl (1,10596257)),(1970,.inr (2,3,[8])),(3784,.inl (1,11225032)),(3817,.inl (1,4352635)),(3813,.inl (1,4316641)),(3796,.inl (1,10595809)),(3826,.inl (2,16434824)),(3806,.inr (6,7,[8])),(456,.inr (1,7,[8])),(489,.inl (1,6974072)),(485,.inl (1,6875960)),(468,.inl (1,11330872)),(498,.inl (1,11761281)),(478,.inl (1,11760833)),(507,.inr (3,0,[8]))]
    [⟨_,exclude8_63 R step⟩,⟨_,exclude8_78 R step⟩,⟨_,exclude8_79 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_81 : R [2168,1672] := by
  exact step [2168,1672] 14537992
    #[(2120,.inr (0,4,[8])),(1288,.inr (3,4,[8,0,-8])),(1313,.inr (1,2,[8])),(2696,.inr (3,5,[8,0,-8])),(2721,.inl (0,11222561)),(2708,.inr (4,5,[8])),(1864,.inr (2,5,[8,0,-8])),(1889,.inl (0,11480609)),(1876,.inl (2,11480609)),(1898,.inr (2,3,[8])),(3784,.inr (2,7,[8,0,-8])),(3809,.inl (1,14140616)),(3796,.inl (1,13972280)),(3818,.inl (2,11221112)),(3805,.inr (5,7,[8])),(3528,.inl (0,16434824)),(3553,.inl (2,16434824)),(3540,.inl (1,11363128)),(3562,.inl (2,11135096)),(3549,.inl (2,11364472)),(3579,.inr (3,6,[8])),(392,.inr (1,6,[8])),(417,.inr (6,7,[-8,-8])),(404,.inl (1,11480609)),(426,.inl (2,8780422)),(413,.inl (2,8747718)),(443,.inl (1,11789505)),(439,.inr (7,0,[8]))]
    [⟨_,exclude8_63 R step⟩,⟨_,exclude8_78 R step⟩,⟨_,exclude8_80 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_82 : R [1672] := by
  exact step [1672] 16373000
    #[(2120,.inr (0,4,[8])),(1288,.inr (3,4,[8,-8])),(1313,.inr (1,2,[8])),(2696,.inr (3,5,[8,-8])),(2721,.inl (1,16434824)),(2708,.inr (4,5,[8])),(1864,.inr (2,5,[8,-8])),(1889,.inl (1,16434376)),(1876,.inl (3,10441242)),(1898,.inr (2,3,[8])),(3272,.inr (2,6,[8,-8])),(3297,.inl (1,16205000)),(3284,.inl (3,10412570)),(3306,.inl (3,12476954)),(3293,.inr (5,6,[8])),(3976,.inl (0,16434824)),(4001,.inl (2,16434824)),(3988,.inl (2,16433683)),(4010,.inl (2,16405011)),(3997,.inl (2,16405018)),(4019,.inr (3,7,[8])),(456,.inr (1,7,[8])),(481,.inl (3,16434824)),(468,.inl (1,14055041)),(490,.inl (1,13825665)),(477,.inl (1,13825217)),(499,.inl (1,11760833)),(510,.inr (6,0,[8]))]
    [⟨_,exclude8_63 R step⟩,⟨_,exclude8_78 R step⟩,⟨_,exclude8_80 R step⟩,⟨_,exclude8_81 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

private theorem exclude8_83 : R [] := by
  exact step [] 16434824
    #[(1096,.inr (0,2,[8])),(1672,.inl (0,16434824)),(1681,.inr (1,3,[8])),(2248,.inl (0,16427208)),(2257,.inl (0,16419025)),(2266,.inr (2,4,[8])),(2824,.inl (0,16362248)),(2833,.inl (0,16354065)),(2842,.inl (0,16288538)),(2851,.inr (3,5,[8])),(3400,.inl (0,15838536)),(3409,.inl (0,15830353)),(3418,.inl (0,15764826)),(3427,.inl (0,15240547)),(3436,.inr (4,6,[8])),(3976,.inl (0,11644808)),(3985,.inl (0,11636625)),(3994,.inl (0,11571098)),(4003,.inl (0,11046819)),(4012,.inl (0,6852524)),(4021,.inr (5,7,[8])),(456,.inr (1,7,[8])),(465,.inl (0,14038136)),(474,.inl (0,14030520)),(483,.inl (0,13965560)),(492,.inl (0,13441848)),(501,.inl (0,9248120)),(510,.inr (6,0,[8]))]
    [⟨_,exclude8_82 R step⟩]
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)

end

theorem certified_8 {X : Type} [AddCommGroup X] (v : Fin 8 → X) (distinct : Function.Injective v)
    (cancel : Function.Injective (fun x : X => (8:ℤ) • x)) :
    ∃ f : Fin 8 → Fin 8, Function.Injective f ∧ Function.Injective
      (fun i => v (f i)+v (f (finRotate 8 i))) := by
  let row (r : ℕ) (q : Fin 8) : ℤ :=
      (if q.val=r%8 then 1 else 0)+(if q.val=r/8%8 then 1 else 0)-
      (if q.val=r/64%8 then 1 else 0)-(if q.val=r/512 then 1 else 0)
  let perm (p : ℕ) (i : Fin 8) : Fin 8 := Fin.ofNat 8 (p/8^i.val%8)
  let R (rs : List ℕ) := ∀ v : Fin 8 → X, Function.Injective v →
    (¬ ∃ f : Fin 8 → Fin 8, Function.Injective f ∧ Function.Injective
      (fun i => v (f i)+v (f (finRotate 8 i)))) →
    (∀ a∈rs, (∑ q, row a q • v q)=0) → False
  by_contra no
  exact (exclude8_83 R (checked_node cancel row perm)) v distinct no (by simp)

end CircularSums

namespace CircularSums

theorem rotate_transport {m n : ℕ} (size : m=n) (i : Fin m) :
    finCongr size (finRotate m i)=finRotate n (finCongr size i) := by
  subst n
  rfl

theorem double_injective {G : Type} [AddCommGroup G] [Fintype G]
    (odd : Odd (Fintype.card G)) : Function.Injective (fun x : G => (2:ℕ) • x) := by
  have cp : (Nat.card G).Coprime 2 := by simpa only [Nat.card_eq_fintype_card] using odd.coprime_two_right
  exact cp.nsmul_right_bijective.injective

/-- Transfer an ordering certificate on labelled inputs to the catalog's equivalence onto A. -/
theorem lift_order {G : Type} [AddCommGroup G] [Fintype G] (odd : Odd (Fintype.card G))
    (A : Finset G) {n : ℕ} (size : A.card=n)
    (solver : ∀ v : Fin n → G, Function.Injective v →
      Function.Injective (fun x : G => (8:ℤ) • x) →
      ∃ f : Fin n → Fin n, Function.Injective f ∧ Function.Injective
        (fun i => v (f i)+v (f (finRotate n i)))) :
    ∃ f : Fin A.card ≃ A, Function.Injective (fun i => (f i : G)+(f (finRotate _ i) : G)) := by
  classical
  let e : Fin n ≃ A := (Finset.equivFinOfCardEq size).symm
  let v (i : Fin n) : G := e i
  have vi : Function.Injective v := Subtype.val_injective.comp e.injective
  have cp : (Nat.card G).Coprime (2^3) := by
    simpa only [Nat.card_eq_fintype_card] using odd.coprime_two_right.pow_right 3
  have cp8 : (Nat.card G).Coprime 8 := by simpa only [show (2:ℕ)^3=8 by decide] using cp
  have hn : Function.Injective (fun x : G => (8:ℕ) • x) := cp8.nsmul_right_bijective.injective
  have eight : Function.Injective (fun x : G => (8:ℤ) • x) := by
    intro y z h
    apply hn
    change ((8:ℕ):ℤ) • y=((8:ℕ):ℤ) • z at h
    simpa only [natCast_zsmul] using h
  obtain ⟨f,fi,hf⟩ := solver v vi eight
  let g : Equiv.Perm (Fin n) := Equiv.ofBijective f ⟨fi,Finite.surjective_of_injective fi⟩
  let p : Fin A.card ≃ Fin n := finCongr size
  refine ⟨(p.trans g).trans e,?_⟩
  intro i j h
  apply p.injective
  apply hf
  change v (f (finCongr size i))+v (f (finCongr size (finRotate A.card i))) =
    v (f (finCongr size j))+v (f (finCongr size (finRotate A.card j))) at h
  simpa only [rotate_transport] using h

end CircularSums

namespace CircularSums

/-- In an odd-length arithmetic progression, the closing edge avoids every other edge.
Doubling being injective separates all the nonclosing edges. -/
theorem odd_progression {X : Type} [AddCommGroup X] {m : ℕ}
    (odd : Odd (m+1)) (v : Fin (m+1) → X) (distinct : Function.Injective v)
    (b x : X) (point : ∀ i, v i=b+i.val • x)
    (double : Function.Injective (fun y : X => (2:ℕ) • y)) :
    Function.Injective (fun i => v i+v (finRotate (m+1) i)) := by
  have short (a c : ℕ) (le : a≤c) (gap : c<a+(m+1)) (eq : a • x=c • x) : a=c := by
    have hsum : a+(c-a)=c := by omega
    have h : a • x+(c-a) • x = a • x+0 := by
      rw [← add_nsmul,hsum,add_zero,eq]
    have hz := add_left_cancel h
    let i : Fin (m+1) := ⟨c-a,by omega⟩
    have zeros : i=0 := distinct (by
      rw [point,point]
      change b+(c-a) • x=b+(0:ℕ) • x
      rw [hz,zero_smul])
    have := congrArg Fin.val zeros
    change c-a=0 at this
    omega
  have interior (i : Fin (m+1)) (hi : i≠Fin.last m) :
      v i+v (finRotate (m+1) i)=b+b+(i.val+i.val+1) • x := by
    rw [point i,point _,coe_finRotate_of_ne_last hi]
    simp only [add_nsmul,one_nsmul]
    abel
  have last : v (Fin.last m)+v (finRotate (m+1) (Fin.last m))=b+b+m • x := by
    rw [finRotate_last,point,point]
    simp only [Fin.val_last,Fin.val_zero,zero_smul,add_zero]
    abel
  have separated (i : Fin (m+1)) (hi : i≠Fin.last m) :
      v i+v (finRotate (m+1) i) ≠ v (Fin.last m)+v (finRotate (m+1) (Fin.last m)) := by
    rw [interior i hi,last]
    intro h
    have eq := add_left_cancel h
    have bound := Fin.val_lt_last hi
    obtain ⟨k,hk⟩ := odd
    by_cases hle : i.val+i.val+1 ≤ m
    · have := short _ _ hle (by omega) eq
      omega
    · have := short _ _ (by omega) (by omega) eq.symm
      omega
  intro i j h
  by_cases hi : i=Fin.last m
  · subst i
    by_contra hj
    exact separated j (Ne.symm hj) h.symm
  by_cases hj : j=Fin.last m
  · subst j
    exact (separated i hi h).elim
  change v i+v (finRotate (m+1) i)=v j+v (finRotate (m+1) j) at h
  rw [interior i hi,interior j hj] at h
  have eq := add_left_cancel h
  have twice : (2:ℕ) • (i.val • x)=(2:ℕ) • (j.val • x) := by
    simp only [add_nsmul,one_nsmul] at eq
    simpa only [two_nsmul] using add_right_cancel eq
  exact distinct (by rw [point i,point j,double twice])

end CircularSums

namespace CircularSums

/-- For the full three-dimensional binary cube, eight edges have only seven possible sums. -/
theorem binary_cube_obstruction :
    ¬ ∃ e : Fin 8 ≃ (Fin 3 → ZMod 2), Function.Injective
      (fun i => e i+e (finRotate 8 i)) := by
  rintro ⟨e,inj⟩
  let sums (i : Fin 8) := e i+e (finRotate 8 i)
  have onto : Function.Surjective (e.symm ∘ sums) :=
    Finite.surjective_of_injective (e.symm.injective.comp inj)
  obtain ⟨i,hi⟩ := onto (e.symm 0)
  have zero : e i+e (finRotate 8 i)=0 := e.symm.injective hi
  have same : e i=e (finRotate 8 i) := by
    ext k
    have eq := congrFun zero k
    change e i k + e (finRotate 8 i) k=0 at eq
    have neg : ∀ x : ZMod 2, -x=x := by decide
    exact (add_eq_zero_iff_eq_neg.mp eq).trans (neg _)
  exact (show ∀ k : Fin 8, k≠finRotate 8 k by decide) i (e.injective same)

end CircularSums

namespace CircularSums

theorem through_eight {G : Type} [AddCommGroup G] [Fintype G]
    (odd : Odd (Fintype.card G)) (A : Finset G) (lo : 2<A.card) (hi : A.card≤8) :
    ∃ f : Fin A.card ≃ A, Function.Injective (fun i => (f i : G)+(f (finRotate _ i) : G)) := by
  have cases : A.card=3 ∨ A.card=4 ∨ A.card=5 ∨ A.card=6 ∨ A.card=7 ∨ A.card=8 := by omega
  rcases cases with h|h|h|h|h|h
  · exact lift_order odd A h order_3
  · exact lift_order odd A h certified_4
  · exact lift_order odd A h certified_5
  · exact lift_order odd A h certified_6
  · exact lift_order odd A h certified_7
  · exact lift_order odd A h certified_8

theorem progression_order {G : Type} [AddCommGroup G] [Fintype G] (A : Finset G)
    (odd : Odd (Fintype.card G)) (length : Odd A.card)
    (progression : ∃ (e : Fin A.card ≃ A) (b x : G), ∀ i, (e i : G)=b+i.val • x) :
    ∃ f : Fin A.card ≃ A, Function.Injective (fun i => (f i : G)+(f (finRotate _ i) : G)) := by
  obtain ⟨e,b,x,point⟩ := progression
  refine ⟨e,?_⟩
  have general {n : ℕ} (oddLength : Odd n) (v : Fin n → G) (vi : Function.Injective v)
      (h : ∀ i, v i=b+i.val • x) : Function.Injective (fun i => v i+v (finRotate n i)) := by
    cases n with
    | zero => exact fun i => Fin.elim0 i
    | succ m => exact odd_progression oddLength v vi b x h (double_injective odd)
  exact general length (fun i => (e i : G)) (Subtype.val_injective.comp e.injective) point

end CircularSums

namespace CircularSums

theorem rotate_value {n : ℕ} (i : Fin n) :
    (finRotate n i).val=if i.val+1<n then i.val+1 else 0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    rw [coe_finRotate]
    split_ifs with h q q <;> simp_all [Fin.ext_iff] <;> omega

/-- Two nonnegative representatives below twice the modulus differ by at most one period. -/
theorem one_period {M a b : ℕ} (ha : a<2*M) (hb : b<2*M) (h : a ≡ b [MOD M]) :
    a=b ∨ a=b+M ∨ b=a+M := by
  change a%M=b%M at h
  by_cases la : a<M
  · rw [Nat.mod_eq_of_lt la] at h
    by_cases lb : b<M
    · rw [Nat.mod_eq_of_lt lb] at h
      omega
    · rw [Nat.mod_eq_sub_mod (by omega : M≤b),Nat.mod_eq_of_lt (by omega)] at h
      omega
  · rw [Nat.mod_eq_sub_mod (by omega : M≤a),Nat.mod_eq_of_lt (by omega)] at h
    by_cases lb : b<M
    · rw [Nat.mod_eq_of_lt lb] at h
      omega
    · rw [Nat.mod_eq_sub_mod (by omega : M≤b),Nat.mod_eq_of_lt (by omega)] at h
      omega

/-- Convert any permutation with distinct modular edge sums into an ordering of an arithmetic progression. -/
theorem lift_progression {G : Type} [AddCommGroup G] {A : Finset G} {n : ℕ} (size : A.card=n)
    (e : Fin A.card ≃ A) (b x : G) (point : ∀ i, (e i : G)=b+i.val • x)
    (p : Fin n → Fin n) (pi : Function.Injective p)
    (rainbow : ∀ i j : Fin n, (p i).val+(p (finRotate n i)).val ≡
      (p j).val+(p (finRotate n j)).val [MOD addOrderOf x] → i=j) :
    ∃ f : Fin A.card ≃ A, Function.Injective (fun i => (f i : G)+(f (finRotate _ i) : G)) := by
  let g := Equiv.ofBijective p ⟨pi,Finite.surjective_of_injective pi⟩
  let t := finCongr size
  let f := ((t.trans g).trans t.symm).trans e
  refine ⟨f,?_⟩
  intro i j h
  apply t.injective
  apply rainbow
  apply nsmul_eq_nsmul_iff_modEq.mp
  change (e (t.symm (p (finCongr size i))) : G)+(e (t.symm (p (finCongr size (finRotate _ i)))) : G) =
    (e (t.symm (p (finCongr size j))) : G)+(e (t.symm (p (finCongr size (finRotate _ j)))) : G) at h
  simp only [rotate_transport,point] at h
  change (b+(p (t i)).val • x)+(b+(p (finRotate n (t i))).val • x) =
    (b+(p (t j)).val • x)+(b+(p (finRotate n (t j))).val • x) at h
  rw [add_nsmul,add_nsmul]
  linear_combination (norm := abel) h

end CircularSums

namespace CircularSums

/-- Swapping two middle entries repairs an even progression when its period leaves two spare places. -/
theorem sparse_progression (k M : ℕ) (large : 3≤k) (room : 2*k+3≤M) (odd : Odd M) :
    ∃ p : Fin (2*k) → Fin (2*k), Function.Injective p ∧ ∀ i j : Fin (2*k),
      (p i).val+(p (finRotate _ i)).val ≡ (p j).val+(p (finRotate _ j)).val [MOD M] → i=j := by
  let swap (i : ℕ) := if i=k then k+1 else if i=k+1 then k else i
  have bound (i : Fin (2*k)) : swap i.val<2*k := by
    have := i.isLt
    simp only [swap]
    split_ifs <;> omega
  let p (i : Fin (2*k)) : Fin (2*k) := ⟨swap i.val,bound i⟩
  have undo (i : ℕ) : swap (swap i)=i := by
    simp only [swap]
    split_ifs <;> omega
  refine ⟨p,?_,?_⟩
  · intro i j eq
    apply Fin.ext
    have h : swap i.val=swap j.val := congrArg Fin.val eq
    simpa only [undo] using congrArg swap h
  let score (a : ℕ) := if a+1=2*k then 2*k-1 else if a+1=k then 2*k else
    if a=k+1 then 2*k+2 else 2*a+1
  have edge (i : Fin (2*k)) : (p i).val+(p (finRotate _ i)).val=score i.val := by
    change swap i.val+swap (finRotate _ i).val=_
    rw [rotate_value]
    have := i.isLt
    simp only [swap,score]
    split_ifs <;> (first | contradiction | omega)
  have limit (i : Fin (2*k)) : score i.val<2*M := by
    have := i.isLt
    simp only [score]
    split_ifs <;> omega
  intro i j h
  rw [edge,edge] at h
  have close := one_period (limit i) (limit j) h
  obtain ⟨m,hm⟩ := odd
  have ib := i.isLt
  have jb := j.isLt
  apply Fin.ext
  simp only [score] at close
  split_ifs at close <;> omega

end CircularSums

namespace CircularSums

/-- A translated cyclic group of odd order with one point removed.
Start the positive half just after its midpoint and follow it by its negative. -/
theorem dense_progression (k : ℕ) (large : 2≤k) :
    ∃ p : Fin (2*k) → Fin (2*k), Function.Injective p ∧ ∀ i j : Fin (2*k),
      (p i).val+(p (finRotate _ i)).val ≡ (p j).val+(p (finRotate _ j)).val [MOD 2*k+1] → i=j := by
  let t := k/2
  have middle : 1≤t ∧ t<k ∧ (k=2*t ∨ k=2*t+1) := by dsimp [t]; omega
  let half (i : ℕ) := if i<k then i else i-k
  let rangeVal (a : ℕ) := if t+a<k then t+a+1 else t+a+1-k
  let r (i : Fin (2*k)) := rangeVal (half i.val)
  have half_lt (i : Fin (2*k)) : half i.val<k := by
    have := i.isLt
    simp only [half]
    split_ifs <;> omega
  have bounds (i : Fin (2*k)) : 1≤r i ∧ r i≤k := by
    have := half_lt i
    simp only [r,rangeVal]
    split_ifs <;> omega
  have r_inj (i j : Fin (2*k)) (h : r i=r j) : half i.val=half j.val := by
    have := half_lt i
    have := half_lt j
    simp only [r,rangeVal] at h
    split_ifs at h <;> omega
  have boundary (i : Fin (2*k)) : r i=t ↔ i.val+1=k ∨ i.val+1=2*k := by
    have := i.isLt
    simp only [r,rangeVal,half]
    split_ifs <;> omega
  have advance (i : Fin (2*k)) :
      r (finRotate _ i)=if r i=k then 1 else r i+1 := by
    have := i.isLt
    simp only [r,rangeVal,half,rotate_value]
    split_ifs <;> omega
  let label (i : Fin (2*k)) := if i.val<k then r i-1 else 2*k-r i
  have label_lt (i : Fin (2*k)) : label i<2*k := by
    have := bounds i
    simp only [label]
    split_ifs <;> omega
  let p (i : Fin (2*k)) : Fin (2*k) := ⟨label i,label_lt i⟩
  refine ⟨p,?_,?_⟩
  · intro i j eq
    have h : label i=label j := congrArg Fin.val eq
    have := bounds i
    have := bounds j
    have ib := i.isLt
    have jb := j.isLt
    apply Fin.ext
    simp only [label] at h
    split_ifs at h with a b b
    · have sub := r_inj i j (by omega)
      simpa [half,a,b] using sub
    · omega
    · omega
    · have sub := r_inj i j (by omega)
      simp [half,a,b] at sub
      omega
  let score (u : ℕ) := if u=t then 2*k else if u=k then k+1 else 2*u+1
  let code (i : Fin (2*k)) := if i.val<k then score (r i) else 2*k+1-score (r i)
  have score_bounds (i : Fin (2*k)) : 0<score (r i) ∧ score (r i)<2*k+1 := by
    have := bounds i
    simp only [score]
    split_ifs <;> omega
  have small (i : Fin (2*k)) : code i<2*k+1 := by
    have := score_bounds i
    simp only [code]
    split_ifs <;> omega
  have separate (i j : Fin (2*k)) :
      (score (r i)=score (r j) → r i=r j) ∧ score (r i)+score (r j)≠2*k+1 := by
    have := bounds i
    have := bounds j
    simp only [score]
    split_ifs <;> omega
  have edge (i : Fin (2*k)) :
      (p i).val+(p (finRotate _ i)).val+2 ≡ code i [MOD 2*k+1] := by
    let raw := label i+label (finRotate _ i)+2
    have hb := boundary i
    have br := bounds i
    have ib := i.isLt
    have hc : raw=code i ∨ raw=code i+(2*k+1) := by
      simp only [raw,code,label,score,advance,rotate_value]
      split_ifs <;> omega
    change raw ≡ code i [MOD 2*k+1]
    rcases hc with a|a
    · rw [a]
    · rw [a]
      simp [Nat.ModEq]
  intro i j h
  have h' := (edge i).symm.trans ((h.add_right 2).trans (edge j))
  have eq := h'.eq_of_lt_of_lt (small i) (small j)
  have sep := separate i j
  have ib := i.isLt
  have jb := j.isLt
  have := score_bounds i
  have := score_bounds j
  apply Fin.ext
  simp only [code] at eq
  split_ifs at eq with a b b
  · have sub := r_inj i j (sep.1 (by omega))
    simpa [half,a,b] using sub
  · omega
  · omega
  · have sub := r_inj i j (sep.1 (by omega))
    simp [half,a,b] at sub
    omega

end CircularSums

namespace CircularSums

/-- A progression of distinct elements contains at most one period of its common difference. -/
theorem length_le_period {G : Type} [AddCommGroup G] [Fintype G] (A : Finset G)
    (e : Fin A.card ≃ A) (b x : G) (point : ∀ i, (e i : G)=b+i.val • x) :
    A.card≤addOrderOf x := by
  by_contra! h
  let i : Fin A.card := ⟨addOrderOf x,h⟩
  let j : Fin A.card := ⟨0,by omega⟩
  have same : (e i : G)=(e j : G) := by
    rw [point,point]
    change b+addOrderOf x • x=b+(0:ℕ) • x
    simp
  have eq := congrArg Fin.val (e.injective (Subtype.ext same))
  change addOrderOf x=0 at eq
  have := addOrderOf_pos x
  omega

/-- Every arithmetic progression in a finite abelian group of odd order admits the requested circle. -/
theorem all_progressions {G : Type} [AddCommGroup G] [Fintype G] (A : Finset G)
    (odd : Odd (Fintype.card G)) (lo : 2<A.card)
    (progression : ∃ (e : Fin A.card ≃ A) (b x : G), ∀ i, (e i : G)=b+i.val • x) :
    ∃ f : Fin A.card ≃ A, Function.Injective (fun i => (f i : G)+(f (finRotate _ i) : G)) := by
  rcases Nat.even_or_odd A.card with ev|od
  · by_cases small : A.card≤8
    · exact through_eight odd A lo small
    obtain ⟨k,hk⟩ := ev
    have size : A.card=2*k := by omega
    obtain ⟨e,b,x,point⟩ := progression
    have period := length_le_period A e b x point
    have periodOdd : Odd (addOrderOf x) := odd.of_dvd_nat (addOrderOf_dvd_card (x := x))
    by_cases dense : addOrderOf x=2*k+1
    · obtain ⟨p,pi,rainbow⟩ := dense_progression k (by omega)
      apply lift_progression size e b x point p pi
      simpa only [dense] using rainbow
    · obtain ⟨m,hm⟩ := periodOdd
      obtain ⟨p,pi,rainbow⟩ := sparse_progression k (addOrderOf x) (by omega) (by omega) ⟨m,hm⟩
      exact lift_progression size e b x point p pi rainbow
  · exact progression_order A odd od progression

end CircularSums

namespace CircularSums

/-- The natural order of an odd interval works modulo every odd period at least its length. -/
theorem odd_interval {n M : ℕ} (length : Odd n) (period : Odd M) (room : n≤M) :
    ∀ i j : Fin n, i.val+(finRotate n i).val ≡ j.val+(finRotate n j).val [MOD M] → i=j := by
  let score (a : ℕ) := if a+1<n then 2*a+1 else n-1
  have edge (i : Fin n) : i.val+(finRotate n i).val=score i.val := by
    rw [rotate_value]
    have := i.isLt
    simp only [score]
    split_ifs <;> omega
  have limit (i : Fin n) : score i.val<2*M := by
    have := i.isLt
    simp only [score]
    split_ifs <;> omega
  intro i j h
  rw [edge,edge] at h
  have close := one_period (limit i) (limit j) h
  obtain ⟨k,hk⟩ := length
  obtain ⟨m,hm⟩ := period
  have ib := i.isLt
  have jb := j.isLt
  apply Fin.ext
  simp only [score] at close
  split_ifs at close <;> omega

/-- A bijection to an interval modulo an odd integer only has to preserve equal pair sums
in the forward direction. It need not extend to a homomorphism on the ambient group. -/
theorem interval_model {G : Type} [AddCommGroup G] [Fintype G] (A : Finset G)
    (odd : Odd (Fintype.card G)) (lo : 2<A.card)
    (model : ∃ (M : ℕ) (e : Fin A.card ≃ A), Odd M ∧ A.card≤M ∧
      ∀ i j k l : Fin A.card, (e i : G)+(e j : G)=(e k : G)+(e l : G) →
        i.val+j.val ≡ k.val+l.val [MOD M]) :
    ∃ f : Fin A.card ≃ A, Function.Injective (fun i => (f i : G)+(f (finRotate _ i) : G)) := by
  by_cases small : A.card≤8
  · exact through_eight odd A lo small
  obtain ⟨M,e,period,room,respects⟩ := model
  have transfer {n : ℕ} (size : A.card=n) (p : Fin n → Fin n) (pi : Function.Injective p)
      (good : ∀ i j : Fin n, (p i).val+(p (finRotate _ i)).val ≡
          (p j).val+(p (finRotate _ j)).val [MOD M] → i=j) :
      ∃ f : Fin A.card ≃ A, Function.Injective (fun i => (f i : G)+(f (finRotate _ i) : G)) := by
    let g := Equiv.ofBijective p ⟨pi,Finite.surjective_of_injective pi⟩
    let t := finCongr size
    let f := ((t.trans g).trans t.symm).trans e
    refine ⟨f,?_⟩
    intro i j h
    apply t.injective
    apply good
    have z := respects (t.symm (p (t i))) (t.symm (p (t (finRotate _ i))))
      (t.symm (p (t j))) (t.symm (p (t (finRotate _ j)))) h
    change (p (finCongr size i)).val+(p (finCongr size (finRotate _ i))).val ≡
      (p (finCongr size j)).val+(p (finCongr size (finRotate _ j))).val [MOD M] at z
    simpa only [rotate_transport] using z
  rcases Nat.even_or_odd A.card with ev|od
  · obtain ⟨k,hk⟩ := ev
    have size : A.card=2*k := by omega
    by_cases dense : M=2*k+1
    · obtain ⟨p,pi,good⟩ := dense_progression k (by omega)
      exact transfer size p pi (by simpa only [dense] using good)
    · obtain ⟨m,hm⟩ := period
      obtain ⟨p,pi,good⟩ := sparse_progression k M (by omega) (by omega) ⟨m,hm⟩
      exact transfer size p pi good
  · exact transfer rfl id Function.injective_id (odd_interval od period room)

/-- Every arithmetic progression is an interval model at the period of its common difference. -/
theorem progression_model {G : Type} [AddCommGroup G] [Fintype G] (A : Finset G)
    (odd : Odd (Fintype.card G)) (e : Fin A.card ≃ A) (b x : G)
    (point : ∀ i, (e i : G)=b+i.val • x) :
    ∃ (M : ℕ) (f : Fin A.card ≃ A), Odd M ∧ A.card≤M ∧
      ∀ i j k l : Fin A.card, (f i : G)+(f j : G)=(f k : G)+(f l : G) →
        i.val+j.val ≡ k.val+l.val [MOD M] := by
  refine ⟨addOrderOf x,e,odd.of_dvd_nat (addOrderOf_dvd_card (x := x)),length_le_period A e b x point,?_⟩
  intro i j k l h
  simp only [point] at h
  apply nsmul_eq_nsmul_iff_modEq.mp
  rw [add_nsmul,add_nsmul]
  linear_combination (norm := abel) h

end CircularSums

namespace OMA.R_mo_363834_R3

/-- Even-cardinality subsets of size at least ten without a modular interval model. -/
def H1 : Prop := ∀ (G : Type) [AddCommGroup G] [Fintype G], Odd (Fintype.card G) →
    ∀ A : Finset G, 10≤A.card → Even A.card →
      (¬ ∃ (M : ℕ) (e : Fin A.card ≃ A), Odd M ∧ A.card≤M ∧
        ∀ i j k l : Fin A.card, (e i : G)+(e j : G)=(e k : G)+(e l : G) →
          i.val+j.val ≡ k.val+l.val [MOD M]) →
      ∃ f : Fin A.card ≃ A, Function.Injective (fun i => (f i : G)+(f (finRotate _ i) : G))

/-- Odd-cardinality subsets of size at least nine without a modular interval model. -/
def H2 : Prop := ∀ (G : Type) [AddCommGroup G] [Fintype G], Odd (Fintype.card G) →
    ∀ A : Finset G, 9≤A.card → Odd A.card →
      (¬ ∃ (M : ℕ) (e : Fin A.card ≃ A), Odd M ∧ A.card≤M ∧
        ∀ i j k l : Fin A.card, (e i : G)+(e j : G)=(e k : G)+(e l : G) →
          i.val+j.val ≡ k.val+l.val [MOD M]) →
      ∃ f : Fin A.card ≃ A, Function.Injective (fun i => (f i : G)+(f (finRotate _ i) : G))

theorem necessary (h : type_of% @OMA.S_mo_363834.main) : H1 ∧ H2 := by
  constructor
  · intro G _ _ odd A big _ _
    exact h G odd A (by omega)
  · intro G _ _ odd A big _ _
    exact h G odd A (by omega)

theorem main : H1 → H2 → type_of% @OMA.S_mo_363834.main := by
  classical
  intro evenCase oddCase G _ _ odd A lo
  by_cases small : A.card≤8
  · exact CircularSums.through_eight odd A lo small
  by_cases model : ∃ (M : ℕ) (e : Fin A.card ≃ A), Odd M ∧ A.card≤M ∧
      ∀ i j k l : Fin A.card, (e i : G)+(e j : G)=(e k : G)+(e l : G) →
        i.val+j.val ≡ k.val+l.val [MOD M]
  · exact CircularSums.interval_model A odd lo model
  rcases Nat.even_or_odd A.card with ev|od
  · obtain ⟨k,hk⟩ := ev
    exact evenCase G odd A (by omega) ⟨k,hk⟩ model
  · exact oddCase G odd A (by omega) od model

end OMA.R_mo_363834_R3
