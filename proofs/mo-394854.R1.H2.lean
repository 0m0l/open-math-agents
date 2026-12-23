import OMAReductions.R_mo_394854_R1
import Mathlib

/-!
# Character counts for lattice polytopes in growing dimension

Credit: @seionwon. Results for a fixed bound on normalized lattice volume,
following the question of Riccardo Pengo (MathOverflow 394854).
-/

namespace LatticePolytopeCounts

open OMA.S_mo_394854 OMA.S_mo_394854.CharacterCode

open Finset Filter
open scoped Topology

/-! ## Zero-sum multisets and finite bounds -/

section Balanced
variable (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]

abbrev Balanced (n : ℕ) := {s : Sym G n // s.toMultiset.sum = 0}

/-- A multiset can be completed to a balanced one with one extra character. -/
def completeOne (n : ℕ) (s : Sym G n) : Balanced G (n+1) × G :=
  let a := -s.toMultiset.sum
  (⟨Sym.cons a s, by change (a ::ₘ s.toMultiset).sum = 0; rw [Multiset.sum_cons]; exact neg_add_cancel _⟩, a)

omit [Fintype G] [DecidableEq G] in
lemma completeOne_injective (n : ℕ) : Function.Injective (completeOne G n) := by
  intro s t h
  have hc := congrArg Prod.snd h
  have he := congrArg (fun p : Balanced G (n+1) × G => p.1.1) h
  change -s.toMultiset.sum = -t.toMultiset.sum at hc
  change Sym.cons (-s.toMultiset.sum) s = Sym.cons (-t.toMultiset.sum) t at he
  rw [hc] at he
  exact (Sym.cons_inj_right _ _ _).mp he

/-- Add one of each character except the mark. The total group sum recovers the mark. -/
def forgetMark (n : ℕ) (p : Balanced G (n+1) × G) : Sym G (n+Fintype.card G) :=
  ⟨p.1.1.toMultiset + (Finset.univ.erase p.2).val, by
    have h : p.1.1.toMultiset.card = n+1 := p.1.1.2
    have hq := Fintype.card_pos (α := G)
    rw [Multiset.card_add,h]
    change n+1+(Finset.univ.erase p.2).card = _
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]; omega⟩

lemma forgetMark_injective (n : ℕ) : Function.Injective (forgetMark G n) := by
  rintro ⟨s,a⟩ ⟨t,b⟩ h
  have he := congrArg Sym.toMultiset h
  change s.1.toMultiset + (Finset.univ.erase a).val = t.1.toMultiset + (Finset.univ.erase b).val at he
  have hs := congrArg Multiset.sum he
  simp only [Multiset.sum_add,s.2,t.2,zero_add] at hs
  have restore (x : G) : x + (Finset.univ.erase x).val.sum = (Finset.univ : Finset G).val.sum := by
    rw [← Multiset.sum_cons]
    exact congrArg Multiset.sum (Multiset.cons_erase (Finset.mem_univ x))
  have ha := restore a
  rw [hs] at ha
  have e : a=b := add_right_cancel (ha.trans (restore b).symm)
  subst b
  exact Prod.ext (Subtype.ext (Sym.ext (add_right_cancel he))) rfl

noncomputable def balancedCard (n : ℕ) : ℕ := Nat.card (Balanced G n)

/-- Finite bounds with a dimension shift independent of n. -/
theorem balanced_sandwich (n : ℕ) :
    Nat.multichoose (Fintype.card G) n ≤ Fintype.card G * balancedCard G (n+1) ∧
    Fintype.card G * balancedCard G (n+1) ≤ Nat.multichoose (Fintype.card G) (n+Fintype.card G) := by
  classical
  let _ : Fintype (Balanced G (n+1)) := Fintype.ofFinite _
  have lo := Fintype.card_le_of_injective _ (completeOne_injective G n)
  have hi := Fintype.card_le_of_injective _ (forgetMark_injective G n)
  simpa only [balancedCard,Nat.card_eq_fintype_card,Fintype.card_prod,Sym.card_sym_eq_multichoose,
    Nat.mul_comm (Fintype.card (Balanced G (n+1))) (Fintype.card G)] using And.intro lo hi

end Balanced

/-! ## Leading terms of the multiset counts -/

lemma linear_ratio (a : ℝ) :
    Tendsto (fun n : ℕ => ((n:ℝ)+a)/((n:ℝ)+1)) atTop (𝓝 1) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have h := (tendsto_const_nhds (x:=a-1)).div_atTop ht
  have g := h.const_add 1
  simp only [add_zero] at g
  apply g.congr
  intro n
  field_simp
  ring

lemma rising_limit (k t : ℕ) :
    Tendsto (fun n : ℕ => (((n+t+1).ascFactorial k : ℕ) : ℝ) / ((n:ℝ)+1)^k)
      atTop (𝓝 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := (linear_ratio ((t:ℝ)+1+k)).mul ih
    simp only [one_mul] at h
    apply h.congr
    intro n
    rw [Nat.ascFactorial_succ,Nat.cast_mul,pow_succ]
    push_cast
    have hn : (n:ℝ)+1 ≠ 0 := by positivity
    field_simp [hn]
    ring

lemma multi_limit (k t : ℕ) :
    Tendsto (fun n : ℕ => ((Nat.multichoose (k+1) (n+t) : ℕ) : ℝ) / ((n:ℝ)+1)^k)
      atTop (𝓝 (1 / (k.factorial:ℝ))) := by
  have h := (rising_limit k t).div_const (k.factorial:ℝ)
  apply h.congr
  intro n
  have e := Nat.ascFactorial_eq_factorial_mul_choose (n+t) k
  rw [Nat.multichoose_eq,show k+1+(n+t)-1=n+t+k by omega,Nat.choose_symm_add]
  rw [e,Nat.cast_mul]
  have hf : (k.factorial:ℝ) ≠ 0 := by positivity
  field_simp

/-- The group has q characters. Among d+1 coordinates the zero-sum constraint costs a factor q. -/
theorem balanced_limit (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] :
    Tendsto (fun d : ℕ => (balancedCard G (d+1) : ℝ) / ((d:ℝ)+1)^(Fintype.card G-1))
      atTop (𝓝 (1 / ((Fintype.card G).factorial:ℝ))) := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α:=G)).ne'
  have hb (n : ℕ) := balanced_sandwich G n
  simp only [hk,Nat.succ_eq_add_one,Nat.add_sub_cancel] at hb ⊢
  have low := multi_limit k 0
  have high := multi_limit k (k+1)
  simp only [Nat.add_zero] at low
  have mid : Tendsto (fun n : ℕ => ((k:ℝ)+1)*(balancedCard G (n+1):ℝ)/((n:ℝ)+1)^k)
      atTop (𝓝 (1/(k.factorial:ℝ))) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le low high
    · intro n
      have h : (((k+1).multichoose n : ℕ) : ℝ) ≤ (((k+1)*balancedCard G (n+1) : ℕ) : ℝ) := Nat.cast_le.mpr (hb n).1
      push_cast at h
      exact div_le_div_of_nonneg_right h (by positivity)
    · intro n
      have h : (((k+1)*balancedCard G (n+1) : ℕ) : ℝ) ≤ (((k+1).multichoose (n+(k+1)) : ℕ) : ℝ) := Nat.cast_le.mpr (hb n).2
      push_cast at h
      exact div_le_div_of_nonneg_right h (by positivity)
  have h := mid.div_const ((k:ℝ)+1)
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  convert h using 1
  · ext n
    have hkp : (k:ℝ)+1 ≠ 0 := by positivity
    field_simp
  · congr 1; rw [div_div, mul_comm]

/-! ## Abelian laws on a labeled finite set -/

lemma sum_all_counts {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (s : Multiset G) :
    (∑ x, s.count x • x) = s.sum := by
  rw [Finset.sum_multiset_count]
  apply (Finset.sum_subset (Finset.subset_univ s.toFinset) ?_).symm
  intro x _ hx
  rw [Multiset.count_eq_zero.mpr (by simpa using hx),zero_nsmul]

noncomputable def tableBalancedEquiv {q : ℕ} (t : Law q) (D : ℕ) :
    @Balanced (Fin q) (tableGroup t) D ≃ ZeroHist t D := by
  let _ := tableGroup t
  let e := Sym.equivNatSumOfFintype (Fin q) D
  refine {
    toFun := fun s => ⟨(e s.1).1,(e s.1).2,?_⟩
    invFun := fun m => ⟨e.symm ⟨m.1,m.2.1⟩,?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · change (∑ x, s.1.toMultiset.count x • x) = 0
    exact (sum_all_counts s.1.toMultiset).trans s.2
  · let u := e.symm ⟨m.1,m.2.1⟩
    have h : (e u).1 = m.1 := congrArg Subtype.val (e.apply_symm_apply ⟨m.1,m.2.1⟩)
    have counts (x : Fin q) : u.toMultiset.count x = m.1 x := congrFun h x
    change u.toMultiset.sum = 0
    rw [← sum_all_counts,Finset.sum_congr rfl (fun x _ => congrArg (fun k : ℕ => k • x) (counts x))]
    exact m.2.2
  · intro s
    exact Subtype.ext (e.symm_apply_apply s.1)
  · intro m
    apply Subtype.ext
    change (e (e.symm ⟨m.1,m.2.1⟩)).1 = m.1
    exact congrArg Subtype.val (e.apply_symm_apply ⟨m.1,m.2.1⟩)

noncomputable def labeledCount (q D : ℕ) := Nat.card (Labeled q D)

lemma labeled_sum (q D : ℕ) : labeledCount q D =
    ∑ t : Law q, @balancedCard (Fin q) (tableGroup t) D := by
  classical
  rw [labeledCount,Nat.card_sigma]
  exact Finset.sum_congr rfl fun t _ => (Nat.card_congr (tableBalancedEquiv t D)).symm

/-- Sum over labeled group tables before identifying relabelings. -/
theorem labeled_limit (q : ℕ) :
    Tendsto (fun d : ℕ => (labeledCount q (d+1) : ℝ) / ((d:ℝ)+1)^(q-1))
      atTop (𝓝 ((Nat.card (Law q):ℝ) / (q.factorial:ℝ))) := by
  classical
  simp_rw [labeled_sum,Nat.cast_sum,Finset.sum_div]
  have oneLaw (t : Law q) := @balanced_limit (Fin q) (tableGroup t) _ _
  simp only [Fintype.card_fin] at oneLaw
  have h := tendsto_finsetSum (Finset.univ : Finset (Law q)) (fun t _ => oneLaw t)
  simpa [Nat.card_eq_fintype_card,div_eq_mul_inv] using h

/-! ## Removing ties in coordinate multiplicities -/

/-- Break ties between multiplicities in their stable sorted order by adding multiples of q. -/
def dimensionShift (q : ℕ) := ∑ j : Fin q, (j.val+1)*q

def padded {q : ℕ} (m : Hist q) (x : Fin q) : ℕ :=
  m x + (((Tuple.sort m).symm x).val+1)*q

lemma padded_strict {q : ℕ} (m : Hist q) : StrictMono (padded m ∘ Tuple.sort m) := by
  intro i j hij
  have hm := Tuple.monotone_sort m hij.le
  change m (Tuple.sort m i) ≤ m (Tuple.sort m j) at hm
  simp only [Function.comp_apply,padded,Equiv.symm_apply_apply]
  have hp : 0<q := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hl := Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_right hij 1) hp
  exact Nat.add_lt_add_of_le_of_lt hm hl

lemma sort_padded {q : ℕ} (m : Hist q) : Tuple.sort m = Tuple.sort (padded m) := by
  apply Tuple.eq_sort_iff.mpr
  refine ⟨(padded_strict m).monotone,?_⟩
  intro i j hl he
  exact False.elim ((padded_strict m hl).ne he)

lemma padded_injective {q : ℕ} : Function.Injective (@padded q) := by
  intro m n he
  have hs : Tuple.sort m = Tuple.sort n := (sort_padded m).trans ((congrArg Tuple.sort he).trans (sort_padded n).symm)
  funext x
  have h := congrFun he x
  simp only [padded,hs] at h
  omega

lemma padded_all_distinct {q : ℕ} (m : Hist q) : Function.Injective (padded m) := by
  intro x y h
  have ht := (padded_strict m).injective (a₁ := (Tuple.sort m).symm x) (a₂ := (Tuple.sort m).symm y)
  apply (Tuple.sort m).symm.injective
  apply ht
  simpa using h

lemma padded_positive {q : ℕ} (m : Hist q) (x : Fin q) : 0 < padded m x := by
  have h : 0 < q := lt_of_le_of_lt (Nat.zero_le _) x.isLt
  unfold padded; positivity

lemma sum_padded {q : ℕ} (m : Hist q) : (∑ x, padded m x) = (∑ x, m x) + dimensionShift q := by
  simp only [padded,Finset.sum_add_distrib,dimensionShift]
  congr 1
  exact (Tuple.sort m).symm.sum_comp (fun j : Fin q => (j.val+1)*q)

lemma weight_padded {q : ℕ} (t : Law q) (m : Hist q) : weight t (padded m) = weight t m := by
  let _ := tableGroup t
  change (∑ x, padded m x • x) = ∑ x, m x • x
  apply Finset.sum_congr rfl
  intro x _
  have hz : q • x = 0 := by simpa only [Fintype.card_fin] using (card_nsmul_eq_zero (x:=x))
  rw [padded,add_nsmul,Nat.mul_comm (_+1) q,mul_nsmul,hz,nsmul_zero,add_zero]

lemma recover_padding {q : ℕ} {m n : Hist q} (e : Equiv.Perm (Fin q))
    (h : ∀ x, padded n (e x) = padded m x) :
    (∀ x, n (e x) = m x) ∧ (∀ j, e (Tuple.sort m j) = Tuple.sort n j) := by
  let σ := (Tuple.sort m).trans e
  have hs : Monotone (padded n ∘ σ) := by
    intro i j hij
    change padded n (e (Tuple.sort m i)) ≤ padded n (e (Tuple.sort m j))
    rw [h,h]
    exact (padded_strict m).monotone hij
  have eq := Tuple.comp_sort_eq_comp_iff_monotone.mpr hs
  have order (i : Fin q) : e (Tuple.sort m i) = Tuple.sort n i := by
    apply padded_all_distinct n
    simpa only [Function.comp_apply,σ,Equiv.trans_apply,← sort_padded n] using congrFun eq i
  refine ⟨?_,order⟩
  intro x
  obtain ⟨i,rfl⟩ := (Tuple.sort m).surjective x
  have ht := h (Tuple.sort m i)
  rw [order] at ht ⊢
  simp only [padded,Equiv.symm_apply_apply] at ht
  omega

noncomputable def transportLaw {q : ℕ} (e : Equiv.Perm (Fin q)) (t : Law q) : Law q := by
  let op := fun x y => e (t.1 (e.symm x) (e.symm y))
  refine ⟨op,?_,?_, e (tableZero t),?_,?_⟩
  · intro x y z; simp only [op,Equiv.symm_apply_apply,t.2.1]
  · intro x y; exact congrArg e (t.2.2.1 _ _)
  · intro x; simp only [op,Equiv.symm_apply_apply,t.2.2.2.choose_spec.1,tableZero,Equiv.apply_symm_apply]
  · intro x
    obtain ⟨y,hy⟩ := t.2.2.2.choose_spec.2 (e.symm x)
    exact ⟨e y, by simp only [op,Equiv.symm_apply_apply,hy,tableZero]⟩

lemma respects_transport {q : ℕ} (e : Equiv.Perm (Fin q)) (t : Law q) :
    Respects e t (transportLaw e t) := by
  intro x y; simp [transportLaw]

noncomputable def equivOfRespects {q : ℕ} {t u : Law q} (e : Equiv.Perm (Fin q)) (h : Respects e t u) :
    Label t ≃+ Label u where
  toEquiv := e
  map_add' := h

lemma weight_relabel {q : ℕ} {t u : Law q} (e : Equiv.Perm (Fin q)) (h : Respects e t u)
    (m n : Hist q) (hh : ∀ x, n (e x)=m x) : e (weight t m) = weight u n := by
  let f := equivOfRespects e h
  change f (∑ x : Label t, m x • x) = ∑ y : Label u, n y • y
  rw [map_sum,← f.toEquiv.sum_comp (fun y : Label u => n y • y)]
  apply Finset.sum_congr rfl; intro x _
  rw [map_nsmul]
  exact congrArg (fun k : ℕ => k • f x) (hh x).symm

noncomputable def renameCode {q D : ℕ} (e : Equiv.Perm (Fin q)) (p : Labeled q D) : Labeled q D := by
  let u := transportLaw e p.1
  let n := p.2.1 ∘ e.symm
  have hh (x : Fin q) : n (e x)=p.2.1 x := by simp [n]
  refine ⟨u,n,((e.symm.sum_comp p.2.1).trans p.2.2.1),?_⟩
  rw [← weight_relabel e (respects_transport e p.1) p.2.1 n hh,p.2.2.2]
  exact (equivOfRespects e (respects_transport e p.1)).map_zero

noncomputable def padCode {q D : ℕ} (p : Labeled q D) : Generating q (D+dimensionShift q) := by
  refine ⟨⟨p.1,padded p.2.1,(sum_padded p.2.1).trans (congrArg (·+dimensionShift q) p.2.2.1),
    (weight_padded p.1 p.2.1).trans p.2.2.2⟩,?_⟩
  apply top_unique; intro x _
  exact AddSubgroup.subset_closure (padded_positive p.2.1 x)

lemma labeled_ext {q D : ℕ} {p s : Labeled q D} (ht : p.1 = s.1) (hm : p.2.1 = s.2.1) : p=s := by
  rcases p with ⟨t,m⟩; rcases s with ⟨u,n⟩
  change t=u at ht; subst u
  exact congrArg (Sigma.mk t) (Subtype.ext hm)

noncomputable def markClass {q D : ℕ} (p : Labeled q D) :
    CodeClass q (D+dimensionShift q) × Equiv.Perm (Fin q) :=
  (Quotient.mk _ (padCode p), Tuple.sort p.2.1)

lemma markClass_injective (q D : ℕ) : Function.Injective (@markClass q D) := by
  intro p s h
  have hq := Quotient.exact (congrArg Prod.fst h)
  have ho : Tuple.sort p.2.1 = Tuple.sort s.2.1 := congrArg Prod.snd h
  obtain ⟨e,ht,hm⟩ := hq
  change Respects e p.1 s.1 at ht
  have h' := recover_padding e (m:=p.2.1) (n:=s.2.1) hm
  have he (x : Fin q) : e x=x := by
    obtain ⟨i,rfl⟩ := (Tuple.sort p.2.1).surjective x
    exact (h'.2 i).trans (congrFun (congrArg DFunLike.coe ho.symm) i)
  apply labeled_ext
  · apply Subtype.ext; funext x y
    simpa only [he] using ht x y
  · funext x; simpa only [he] using (h'.1 x).symm

noncomputable def labeledRep {q D : ℕ} (p : CodeClass q D × Equiv.Perm (Fin q)) :
    Labeled q (D+dimensionShift q) := renameCode p.2 (padCode p.1.out.1).1

lemma labeledRep_injective (q D : ℕ) : Function.Injective (@labeledRep q D) := by
  rintro ⟨c,e⟩ ⟨d,f⟩ h
  let a := c.out
  let b := d.out
  have hm := congrArg (fun z : Labeled q (D+dimensionShift q) => z.2.1) h
  have ht := congrArg (fun z : Labeled q (D+dimensionShift q) => z.1.1) h
  change padded a.1.2.1 ∘ e.symm = padded b.1.2.1 ∘ f.symm at hm
  let g := e.trans f.symm
  have hpad (x : Fin q) : padded b.1.2.1 (g x) = padded a.1.2.1 x := by
    simpa only [g,Equiv.trans_apply,Function.comp_apply,Equiv.symm_apply_apply] using (congrFun hm (e x)).symm
  have hr := recover_padding g hpad
  have htab : Respects g a.1.1 b.1.1 := by
    intro x y
    have heq := congrFun (congrFun ht (e x)) (e y)
    change e (a.1.1.1 (e.symm (e x)) (e.symm (e y))) = f (b.1.1.1 (f.symm (e x)) (f.symm (e y))) at heq
    simpa only [g,Equiv.trans_apply,Equiv.symm_apply_apply] using congrArg f.symm heq
  have ce : c=d := by
    have hrel : (orbitRelation q D).r a b := ⟨g,htab,hr.1⟩
    exact c.out_eq.symm.trans ((Quotient.sound hrel).trans d.out_eq)
  subst d
  apply congrArg (fun u : Equiv.Perm (Fin q) => (c,u))
  apply Equiv.ext; intro x
  have eq : g x=x := padded_all_distinct a.1.2.1 (hpad x)
  exact (f.symm_apply_eq.mp eq)

lemma orbit_sandwich (q D : ℕ) :
    labeledCount q D ≤ codeCount q (D+dimensionShift q) * q.factorial ∧
    codeCount q D * q.factorial ≤ labeledCount q (D+dimensionShift q) := by
  classical
  have h₁ := Nat.card_le_card_of_injective _ (markClass_injective q D)
  have h₂ := Nat.card_le_card_of_injective _ (labeledRep_injective q D)
  have hp : Nat.card (Equiv.Perm (Fin q)) = q.factorial := by simp [Nat.card_eq_fintype_card,Fintype.card_perm]
  simp only [Nat.card_prod,hp] at h₁ h₂
  exact ⟨h₁,h₂⟩

/-- Translating the dimension by a fixed amount preserves a polynomial leading term. -/
lemma shifted_limit_iff (f : ℕ → ℝ) (shift degree : ℕ) (c : ℝ) :
    Tendsto (fun n : ℕ => f (n+shift) / ((n:ℝ)+1)^degree) atTop (𝓝 c) ↔
    Tendsto (fun n : ℕ => f n / ((n:ℝ)+1)^degree) atTop (𝓝 c) := by
  let a := fun n : ℕ => (((n+shift : ℕ) : ℝ)+1)/((n:ℝ)+1)
  have ha : Tendsto a atTop (𝓝 1) := by
    simpa only [a,Nat.cast_add,add_assoc] using linear_ratio ((shift:ℝ)+1)
  have hp := ha.pow degree
  simp only [one_pow] at hp
  rw [← tendsto_add_atTop_iff_nat (f:=fun n : ℕ => f n / ((n:ℝ)+1)^degree) shift]
  constructor
  · intro h
    have ht := h.div hp (by norm_num : (1:ℝ) ≠ 0)
    rw [div_one] at ht
    apply ht.congr; intro n
    dsimp only [a,Pi.div_apply,Pi.mul_apply]; rw [div_pow]
    have hn : (n:ℝ)+1 ≠ 0 := by positivity
    have hs : (((n+shift : ℕ) : ℝ)+1) ≠ 0 := by positivity
    field_simp
  · intro h
    have ht := h.mul hp
    rw [mul_one] at ht
    apply ht.congr; intro n
    dsimp only [a,Pi.div_apply,Pi.mul_apply]; rw [div_pow]
    have hn : (n:ℝ)+1 ≠ 0 := by positivity
    have hs : (((n+shift : ℕ) : ℝ)+1) ≠ 0 := by positivity
    field_simp

/-- Unlabelled generating zero-sum multisets have leading coefficient number of laws/(q!)². -/
theorem orbit_limit (q : ℕ) :
    Tendsto (fun d : ℕ => (codeCount q (d+1) : ℝ) / ((d:ℝ)+1)^(q-1))
      atTop (𝓝 ((Nat.card (Law q):ℝ) / (q.factorial:ℝ)^2)) := by
  let k := dimensionShift q
  let c : ℝ := (Nat.card (Law q):ℝ) / (q.factorial:ℝ)
  have low := labeled_limit q
  have high := (shifted_limit_iff (fun n => (labeledCount q (n+1):ℝ)) (k+k) (q-1) c).mpr low
  have mid : Tendsto (fun n : ℕ => (codeCount q (n+k+1):ℝ)*(q.factorial:ℝ)/((n:ℝ)+1)^(q-1)) atTop (𝓝 c) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le low high
    · intro n
      have h := (orbit_sandwich q (n+1)).1
      change _ ≤ codeCount q (n+1+k)*q.factorial at h
      rw [show n+1+k=n+k+1 by omega] at h
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hc : (labeledCount q (n+1):ℝ) ≤ ((codeCount q (n+k+1)*q.factorial : ℕ):ℝ) := Nat.cast_le.mpr h
      simpa only [Nat.cast_mul] using hc
    · intro n
      have h := (orbit_sandwich q (n+k+1)).2
      change _ ≤ labeledCount q (n+k+1+k) at h
      rw [show n+k+1+k=n+(k+k)+1 by omega] at h
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hc : ((codeCount q (n+k+1)*q.factorial : ℕ):ℝ) ≤ (labeledCount q (n+(k+k)+1):ℝ) := Nat.cast_le.mpr h
      simpa only [Nat.cast_mul] using hc
  apply (shifted_limit_iff (fun n => (codeCount q (n+1):ℝ)) k (q-1) _).mp
  have h := mid.div_const (q.factorial:ℝ)
  have hf : (q.factorial:ℝ) ≠ 0 := by positivity
  convert h using 1
  · ext n; field_simp
  · congr 1; simp only [c,div_div,pow_two]

end LatticePolytopeCounts

theorem OMA.solution : OMA.R_mo_394854_R1.H2 := by
  intro v _
  exact LatticePolytopeCounts.orbit_limit v
