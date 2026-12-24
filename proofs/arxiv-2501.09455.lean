import OMAStatements.S_arxiv_2501_09455
import Mathlib

/-!
# A countable dense homogeneous Bernstein subgroup of the 2-adic integers

A disproof of Conjecture 4.2 of Agostini, Medini and Zdomskyy.

The construction uses restricted series, encoded by coherent polynomials
modulo powers of two. Dickson's lemma gives a finite set of monomials
whose weights suffice to detect nonvanishing. Interpolating two dense
sequences by polynomial corrections, we branch at every step. The split
is chosen to distinguish all bounded monomial weights at distinct
residue classes, even after imposing exact interpolation at old points.

For each finite expression in the group operations, old maps and the
new map and inverse, each forbidden value excludes only countably many
branches. The Chart argument gives coordinates for the distinct new
calls on an uncountable set of branches. In these coordinates the
expression is a restricted series taking at least one value in the old
group. Two branches first differing sufficiently late give a test point.

This permits a recursion of length continuum, without any regularity
hypothesis on the continuum. Each Cantor copy acquires both a member
of the subgroup and a permanent nonmember.
-/
noncomputable section

section
open Filter Topology MvPolynomial

namespace CDH
abbrev R := ℤ_[2]
abbrev red (n : ℕ) := PadicInt.toZModPow (p := 2) n
variable {ι : Type} [Fintype ι]
theorem rz {k : ℕ} {a : R} (ha : a ≠ 0) : red k a = 0 ↔ k ≤ a.valuation := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, PadicInt.mem_span_pow_iff_le_valuation a ha]

theorem reduce_dvd {k : ℕ} {a : R} : red k a = 0 ↔ (2 : R)^k ∣ a := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  norm_num

def Reg (f : (ι → R) → R) : Prop :=
  ∃ p : ℕ → MvPolynomial ι R,
    (∀ k n, k ≤ n → MvPolynomial.map (red k) (p k) = MvPolynomial.map (red k) (p n)) ∧
    ∀ k x, red k (eval x (p k)) = red k (f x)

abbrev Expn (ι : Type) := (ι →₀ ℕ) × ℕ
def wt (x : ι → R) (a : Expn ι) := a.2 + ∑ i, a.1 i * (x i).valuation

theorem wt_strict {x : ι → R} (hx : ∀ i, 0 < (x i).valuation) :
    StrictMono (wt x) := by
  intro a b h
  have he : ∀ i, a.1 i * (x i).valuation ≤ b.1 i * (x i).valuation :=
    fun i => Nat.mul_le_mul_right _ (h.le.1 i)
  by_cases hab : a.2 < b.2
  · exact add_lt_add_of_lt_of_le hab (Finset.sum_le_sum fun i _ => he i)
  obtain ⟨i,hi⟩ : ∃ i, a.1 i < b.1 i := by
    by_contra! h'
    exact h.not_ge ⟨h', le_of_not_gt hab⟩
  exact add_lt_add_of_le_of_lt h.le.2 (Finset.sum_lt_sum (fun j _ => he j)
    ⟨i, Finset.mem_univ _, Nat.mul_lt_mul_of_pos_right hi (hx i)⟩)

theorem valmon {x : ι → R} (hx : ∀ i, x i ≠ 0) {a : R} (ha : a ≠ 0) (d : ι →₀ ℕ) :
    (a * ∏ i, x i ^ d i).valuation = wt x (d,a.valuation) := by
  classical
  have aux (s : Finset ι) : (∏ i ∈ s, x i ^ d i).valuation =
      ∑ i ∈ s, d i * (x i).valuation := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, PadicInt.valuation_mul
        (pow_ne_zero _ (hx i)) (Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hx j)),
        PadicInt.valuation_pow, ih]
  rw [PadicInt.valuation_mul ha (Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hx j)), aux]
  rfl


theorem reg_test {f : (ι → R) → R} (hf : Reg f) (hn : ∃ x, f x ≠ 0) :
    ∃ S : Finset (Expn ι), ∀ (x : ι → R), (∀ i, 0 < (x i).valuation) →
      Set.InjOn (wt x) S → f x ≠ 0 := by
  classical
  obtain ⟨p,hp,he⟩ := hf
  let P : Expn ι → Prop := fun a => red (a.2+1) (coeff a.1 (p (a.2+1))) ≠ 0
  have p_iff (d : ι →₀ ℕ) (v k : ℕ) (hvk : v < k) :
      P (d,v) ↔ red (v+1) (coeff d (p k)) ≠ 0 := by
    change red (v+1) (coeff d (p (v+1))) ≠ 0 ↔ _
    rw [← coeff_map, hp _ _ hvk, coeff_map]
  have aux (k : ℕ) (d : ι →₀ ℕ) (hd : coeff d (p k) ≠ 0)
      (hlt : (coeff d (p k)).valuation < k) : P (d,(coeff d (p k)).valuation) := by
    rw [p_iff _ _ k hlt, ne_eq, rz hd]
    omega
  have ex : ∃ a, P a := by
    obtain ⟨x,hx⟩ := hn
    let k := (f x).valuation+1
    have hex : ∃ d, red k (coeff d (p k)) ≠ 0 := by
      by_contra! h
      have hh := he k x
      rw [eval_eq', map_sum, Finset.sum_eq_zero (fun d _ => by rw [map_mul,h,zero_mul]),
        eq_comm, rz hx] at hh
      exact Nat.not_succ_le_self _ hh
    obtain ⟨d,hd⟩ := hex
    have hd' : coeff d (p k) ≠ 0 := by intro h; exact hd (by rw [h,map_zero])
    exact ⟨_,aux k d hd' (lt_of_not_ge (mt (rz hd').mpr hd))⟩
  have hs : {a | Minimal P a}.Finite :=
    WellQuasiOrderedLE.finite_of_isAntichain (fun a ha b hb hab h =>
      hab (le_antisymm h (hb.2 ha.1 h)))
  let S := hs.toFinset
  have mem (a) : a ∈ S ↔ Minimal P a := hs.mem_toFinset
  obtain ⟨b,hb⟩ := ex
  obtain ⟨c,_,hc⟩ := exists_minimal_le_of_wellFoundedLT P b hb
  refine ⟨S, fun x hx hinj hz => ?_⟩
  have hx' (i) : x i ≠ 0 := by
    intro hi
    have := hx i
    simp [hi] at this
  obtain ⟨a,ha,hm⟩ := S.exists_min_image (wt x) ⟨c,(mem c).mpr hc⟩
  let k := wt x a + 1
  have hka : a.2 < k := Nat.lt_succ_of_le (Nat.le_add_right _ _)
  have hc' := (p_iff a.1 a.2 k hka).mp ((mem a).mp ha).1
  have ha' : coeff a.1 (p k) ≠ 0 := by intro h; exact hc' (by rw [h,map_zero])
  have nz (d : ι →₀ ℕ) (hd : coeff d (p k) ≠ 0) :
      coeff d (p k) * ∏ i, x i ^ d i ≠ 0 :=
    mul_ne_zero hd (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hx' i))
  have hh := he k x
  rw [hz,map_zero,eval_eq',map_sum,Finset.sum_eq_single_of_mem a.1
    (mem_support_iff.mpr ha'),rz (nz _ ha'),valmon hx' ha'] at hh
  · have hl := lt_of_not_ge (mt (rz ha').mpr hc')
    change a.2 + (∑ i, a.1 i * (x i).valuation) + 1 ≤ (coeff a.1 (p k)).valuation + (∑ i, a.1 i * (x i).valuation) at hh
    omega
  · intro d hd hne
    have hd' := mem_support_iff.mp hd
    rw [rz (nz _ hd'),valmon hx' hd']
    by_contra! h
    let b : Expn ι := (d,(coeff d (p k)).valuation)
    have hbk : b.2 < k := lt_of_le_of_lt (Nat.le_add_right _ _) h
    obtain ⟨c,hcb,hc⟩ := exists_minimal_le_of_wellFoundedLT P b (aux k d hd' hbk)
    have hcs := (mem c).mpr hc
    have hba : wt x b ≤ wt x a := Nat.le_of_lt_succ h
    have hbc : c = b := hcb.eq_or_lt.resolve_right fun hl =>
      (wt_strict hx hl).not_ge (hba.trans (hm c hcs))
    subst c
    exact hne (congrArg Prod.fst (hinj hcs ha (le_antisymm hba (hm b hcs))))

end CDH
end

section
open Filter Topology Polynomial

namespace CDH
open PadicInt

theorem val_two : (2:R).valuation = 1 := by simpa using valuation_p (p := 2)

theorem val_low {x y : R} (hx : x ≠ 0) (hy : y = 0 ∨ x.valuation < y.valuation) :
    x + y ≠ 0 ∧ (x + y).valuation = x.valuation := by
  rcases hy with rfl|hy
  · simp [hx]
  have h : red (x.valuation+1) (x+y) ≠ 0 := by
    rw [map_add, (rz (show y ≠ 0 from by intro e; simp [e] at hy)).mpr hy, add_zero,
      ne_eq, rz hx]
    omega
  have hn : x+y ≠ 0 := by intro e; exact h (by rw [e,map_zero])
  rw [ne_eq,rz hn] at h
  exact ⟨hn,le_antisymm (by omega)
    ((min_eq_left hy.le).symm.le.trans (le_valuation_add hn))⟩

theorem red_down {m n : ℕ} (hm : m ≤ n) {x y : R} (h : red n x = red n y) :
    red m x = red m y := by
  rw [← sub_eq_zero, ← map_sub, reduce_dvd] at h ⊢
  exact (pow_dvd_pow _ hm).trans h

theorem red_all {x y : R} (h : ∀ k, red k x = red k y) : x = y := by
  by_contra hn
  have he := h ((x-y).valuation + 1)
  rw [← sub_eq_zero, ← map_sub,rz (sub_ne_zero.mpr hn)] at he
  omega

abbrev Cells (k : ℕ) := ZMod (2^k)
abbrev Code (k : ℕ) := Cells k → Fin (k+1)
variable {k : ℕ}

def realizes (k : ℕ) (u : Cells k → ℕ) : Prop :=
  ∃ q : R[X], ∀ x : R, q.eval x ≠ 0 ∧ (q.eval x).valuation = u (red k x)

theorem kernel_pair (hk : 0 < k) (r : Cells k) :
    ∃ u v : Cells k → ℕ, realizes k u ∧ realizes k v ∧
      ∀ a, v a = u a + if a = r then 2 else 0 := by
  let g (j : ℕ) (x : R) := (x - (r.val : R))^4 + 2^j
  let h (j : ℕ) (x : R) := if red k x = r then j else 4*(x - (r.val:R)).valuation
  have aux (j : ℕ) (h1 : 4*k ≤ j+3) (h2 : j < 4*k)
      (x : R) : g j x ≠ 0 ∧ (g j x).valuation = h j x := by
    have e : red k (r.val : R) = r := by rw [map_natCast, ZMod.natCast_zmod_val]
    have v : ((2:R)^j).valuation = j := by rw [valuation_pow,val_two,mul_one]
    dsimp [h,g]
    split_ifs with he
    · rw [add_comm]
      nth_rw 3 [← v]
      apply val_low (pow_ne_zero _ two_ne_zero)
      by_cases hn : x - (r.val:R) = 0
      · exact Or.inl (by rw [hn,zero_pow (by decide : 4 ≠ 0)])
      have hl := (rz (k := k) hn).mp (by rw [map_sub,he,e,sub_self])
      right
      rw [v,valuation_pow]
      omega
    · have hn : x - (r.val:R) ≠ 0 := sub_ne_zero.mpr (by intro ht; exact he (ht ▸ e))
      have hl : (x - (r.val:R)).valuation < k := by
        rw [← not_le, ← rz hn,map_sub,e, sub_eq_zero]
        exact he
      rw [← valuation_pow]
      apply val_low (pow_ne_zero _ hn)
      right
      rw [valuation_pow,v]
      omega


  let w (j : ℕ) (a : Cells k) := h j (a.val : R)
  have hw (j : ℕ) (h1 : 4*k ≤ j+3) (h2 : j < 4*k) : realizes k (w j) := by
    refine ⟨(X - C (r.val : R))^4 + C (2^j), fun x => ?_⟩
    rw [eval_add,eval_pow,eval_sub,eval_X,eval_C,eval_C]
    refine ⟨(aux j h1 h2 x).1,(aux j h1 h2 x).2.trans ?_⟩
    dsimp [w,h]
    rw [map_natCast, ZMod.natCast_zmod_val]
    split_ifs with he
    · rfl
    have le (a b : R) (ea : red k a = red k x) (eb : red k b = red k x) :
        (a - (r.val:R)).valuation ≤ (b - (r.val:R)).valuation := by
      have nz (t : R) (e : red k t = red k x) : t - (r.val:R) ≠ 0 := by
        intro ht
        rw [sub_eq_zero.mp ht,map_natCast,ZMod.natCast_zmod_val] at e
        exact he e.symm
      have hl : (a - (r.val:R)).valuation ≤ k := by
        by_contra! h'
        apply he
        have := (rz (nz a ea)).mpr h'.le
        rwa [map_sub,ea,map_natCast,ZMod.natCast_zmod_val,sub_eq_zero] at this
      rw [← rz (nz b eb),map_sub,sub_eq_zero,red_down hl (eb.trans ea.symm),
        ← sub_eq_zero, ← map_sub,rz (nz a ea)]
    have et : red k ((red k x).val : R) = red k x := by rw [map_natCast,ZMod.natCast_zmod_val]
    rw [le_antisymm (le _ _ rfl et) (le _ _ et rfl)]
  refine ⟨_,_,hw (4*k-3) (by omega) (by omega),hw (4*k-1) (by omega) (by omega),fun a => ?_⟩
  dsimp [w,h]
  rw [map_natCast,ZMod.natCast_zmod_val]
  split <;> omega


def cost (u : Cells k → ℕ) (d : Code k) := ∑ a, (d a).val * u a

theorem separate (hk : 0 < k) {d e : Code k} (h : d ≠ e) :
    ∃ u, realizes k u ∧ cost u d ≠ cost u e := by
  obtain ⟨r,hr⟩ := Function.ne_iff.mp h
  obtain ⟨u,v,hu,hv,he⟩ := kernel_pair hk r
  by_contra! h'
  have eq (m : Code k) : cost v m = cost u m + (m r).val * 2 := by
    simp only [cost,he,mul_add,Finset.sum_add_distrib,mul_ite,mul_zero,
      Finset.sum_ite_eq',Finset.mem_univ,if_true]
  have hv' := h' _ hv
  rw [eq,eq,h' _ hu] at hv'
  exact hr (Fin.ext (by omega))

theorem code_exists (hk : 0 < k) :
    ∃ u, realizes k u ∧ Function.Injective (cost u) := by
  classical
  have aux (s : Finset (Code k × Code k)) :
      ∃ u, realizes k u ∧ ∀ a ∈ s, a.1 ≠ a.2 → cost u a.1 ≠ cost u a.2 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 0,⟨1,by simp⟩,by simp⟩
    | @insert p s _ ih =>
      obtain ⟨u,hu,hs⟩ := ih
      by_cases hp : p.1 = p.2
      · exact ⟨u,hu,by simpa [hp] using hs⟩
      obtain ⟨v,hv,hp'⟩ := separate hk hp
      obtain ⟨N,hN⟩ := (Set.finite_range (cost v)).bddAbove
      let w := fun a => (N+1)*u a + v a
      have hw : realizes k w := by
        obtain ⟨f,hf⟩ := hu
        obtain ⟨g,hg⟩ := hv
        refine ⟨f^(N+1)*g, fun x => ?_⟩
        rw [eval_mul,eval_pow]
        refine ⟨mul_ne_zero (pow_ne_zero _ (hf x).1) (hg x).1,?_⟩
        rw [valuation_mul (pow_ne_zero _ (hf x).1) (hg x).1,valuation_pow,(hf x).2,(hg x).2]
      have eq (m : Code k) : cost w m = (N+1)*cost u m + cost v m := by
        simp only [w,cost,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun _ _ => by ring
      have lim (m : Code k) : cost v m < N+1 := Nat.lt_succ_of_le (hN (Set.mem_range_self m))
      refine ⟨w,hw,fun a ha hne he => ?_⟩
      rw [eq,eq] at he
      have hh := congrArg (· % (N+1)) he
      simp only [Nat.mul_add_mod,Nat.mod_eq_of_lt (lim _)] at hh
      rcases Finset.mem_insert.mp ha with rfl|ha
      · exact hp' hh
      · exact hs a ha hne (Nat.eq_of_mul_eq_mul_left (by omega : 0 < N+1)
          (Nat.add_right_cancel (he.trans (by rw [hh]))))
  obtain ⟨u,hu,h⟩ := aux Finset.univ
  exact ⟨u,hu,fun d e he => by_contra fun hd => h (d,e) (Finset.mem_univ _) hd he⟩


variable {ι : Type} [Fintype ι]

def Fits (k : ℕ) (d : Expn ι) := d.2 ≤ k ∧ ∀ i, d.1 i ≤ k

def Tests (k : ℕ) (x : ι → R) : Prop :=
  (∀ i, 0 < (x i).valuation) ∧ Set.InjOn (wt x) {d | Fits k d}

theorem cost_push {r : ι → Cells k} (hr : Function.Injective r) (u : Cells k → ℕ)
    (d : ι → ℕ) (hd : ∀ i, d i ≤ k) :
    ∃ a : Code k, cost u a = ∑ i, d i * u (r i) ∧ ∀ i, (a (r i)).val = d i := by
  classical
  let a := Function.extend r (fun i => (⟨d i, Nat.lt_succ_of_le (hd i)⟩ : Fin (k+1))) (fun _ => 0)
  have he (i) : (a (r i)).val = d i := by simp only [a,hr.extend_apply]
  refine ⟨a,?_,he⟩
  unfold cost
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image r)) (fun b _ hb => ?_),
    Finset.sum_image hr.injOn]
  · simp only [he]
  · simp only [Finset.mem_image,Finset.mem_univ,true_and] at hb
    simp [a,Function.extend_apply' _ _ _ hb]

def strong (k : ℕ) (q : R[X]) : Prop :=
  ∀ (ι : Type) [Fintype ι] (z x : ι → R), Function.Injective (fun i => red k (z i)) →
    (∀ i, q.eval (z i) ≠ 0) →
    (∀ i, (x i).valuation = (q.eval (z i)).valuation) → Tests k x

theorem perturb (hk : 0 < k) (p : R[X]) :
    ∃ q : R[X], C 2 * p ∣ q ∧ (∀ z, q.eval z = 0 ↔ p.eval z = 0) ∧ strong k q := by
  classical
  obtain ⟨u,⟨f,hf⟩,hu⟩ := code_exists hk
  obtain ⟨N,hN⟩ := (Set.finite_range (cost u)).bddAbove
  let L := (k+1)*(N+1)
  have hl : 0 < L := by unfold L; positivity
  let q := (C 2 * p)^L * f^(k+1)
  have eq (z : R) : q.eval z = (2 * p.eval z)^L * (f.eval z)^(k+1) := by
    simp only [q,eval_mul,eval_pow,eval_C]
  have zero (z : R) : q.eval z = 0 ↔ p.eval z = 0 := by
    rw [eq,mul_eq_zero,pow_eq_zero_iff hl.ne',mul_eq_zero]
    simp only [two_ne_zero, false_or, pow_ne_zero _ (hf z).1, or_false]
  refine ⟨q,dvd_mul_of_dvd_left (dvd_pow_self _ hl.ne') _,zero,?_⟩
  intro ι _ z x hr hn he
  let b := fun i => 1+(p.eval (z i)).valuation
  have hx (i) : (x i).valuation = L*b i + (k+1)*u (red k (z i)) := by
    rw [he,eq,valuation_mul (pow_ne_zero _ (mul_ne_zero two_ne_zero
      (mt (zero _).mpr (hn i)))) (pow_ne_zero _ (hf _).1),valuation_pow,valuation_pow,
      valuation_mul two_ne_zero (mt (zero _).mpr (hn i)),val_two,(hf _).2]
  refine ⟨fun i => ?_,?_⟩
  · rw [hx]
    unfold b
    positivity
  have key (d : Expn ι) (hd : Fits k d) :
      ∃ a : Code k, wt x d % L = (k+1)*cost u a + d.2 ∧ ∀ i, (a (red k (z i))).val = d.1 i := by
    obtain ⟨a,ha,ha'⟩ := cost_push hr u d.1 hd.2
    refine ⟨a,?_,ha'⟩
    have hh : wt x d = L*(∑ i, d.1 i * b i) + ((k+1)*cost u a + d.2) := by
      simp only [wt,hx,ha,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
      simp only [mul_left_comm (d.1 _) L, mul_left_comm (d.1 _) (k+1)]
      ac_rfl
    have hc : (k+1)*cost u a ≤ (k+1)*N :=
      Nat.mul_le_mul_left _ (hN (Set.mem_range_self a))
    rw [hh,Nat.mul_add_mod,Nat.mod_eq_of_lt]
    unfold L
    rw [Nat.mul_succ]
    have := hd.1
    omega
  intro d hd e he' h
  obtain ⟨a,ha,ha'⟩ := key d hd
  obtain ⟨a',hb,hb'⟩ := key e he'
  rw [h,hb] at ha
  have h2 := congrArg (· % (k+1)) ha
  rw [Nat.mul_add_mod,Nat.mul_add_mod,Nat.mod_eq_of_lt (Nat.lt_succ_of_le (show Fits k e from he').1),
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le (show Fits k d from hd).1)] at h2
  rw [h2] at ha
  have heq := hu (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) (Nat.add_right_cancel ha))
  exact Prod.ext (Finsupp.ext fun i => by rw [← ha',← hb',heq]) h2.symm

end CDH
end

section
open Filter Topology Polynomial

namespace CDH
open PadicInt

def Near (p : R[X]) := C 2 ∣ p - X

theorem Near.form {p : R[X]} (hp : Near p) : ∃ q, p = X + C 2 * q := by
  obtain ⟨q,hq⟩ := hp
  exact ⟨q,by rw [← hq]; ring⟩

theorem Near.inverse {p : R[X]} (hp : Near p) (k : ℕ) :
    ∃ q : R[X], (C 2)^k ∣ q.comp p - X := by
  obtain ⟨g,rfl⟩ := hp.form
  induction k with
  | zero => exact ⟨X, by rw [pow_zero]; apply one_dvd⟩
  | succ k ih =>
    obtain ⟨q,hq⟩ := ih
    refine ⟨X - C 2 * g.comp q, ?_⟩
    rw [sub_comp, X_comp,mul_comp,C_comp,comp_assoc,pow_succ']
    generalize he : q.comp (X + C 2 * g) = w at *
    rw [show X + C 2 * g - C 2 * g.comp w - X = C 2 * (g - g.comp w) by ring]
    apply mul_dvd_mul_left
    have hh := sub_dvd_eval_sub X w (g.map C)
    rw [eval_map,eval_map] at hh
    change X - w ∣ g.comp X - g.comp w at hh
    rw [comp_X] at hh
    exact (dvd_sub_comm.mp hq).trans hh

def Series (f : R → R) : Prop :=
  ∃ p : ℕ → R[X], (∀ k, Near (p k)) ∧
    (∀ k n, k ≤ n → (C 2)^k ∣ p k - p n) ∧
    ∀ k x, red k ((p k).eval x) = red k (f x)

theorem eq_mod {k : ℕ} {p q : R[X]} (h : (C 2)^k ∣ p - q) :
    p.map (red k) = q.map (red k) := by
  have hh := Polynomial.map_dvd (red k) h
  rw [← C_pow,Polynomial.map_C,reduce_dvd.mpr (dvd_refl _),map_zero,Polynomial.map_sub,
    zero_dvd_iff,sub_eq_zero] at hh
  exact hh

variable {ι : Type}

theorem Reg.const (a : R) : Reg (fun _ : ι → R => a) :=
  ⟨fun _ => MvPolynomial.C a,fun _ _ _ => rfl,by simp⟩

theorem Reg.proj (i : ι) : Reg (fun x : ι → R => x i) :=
  ⟨fun _ => MvPolynomial.X i,fun _ _ _ => rfl,by simp⟩

variable {f g : (ι → R) → R}

theorem Reg.add (hf : Reg f) (hg : Reg g) : Reg fun x => f x + g x := by
  obtain ⟨p,hp,he⟩ := hf
  obtain ⟨q,hq,hf⟩ := hg
  exact ⟨fun k => p k + q k,fun k n h => by rw [map_add,map_add,hp k n h,hq k n h],
    fun k x => by rw [map_add,map_add,map_add,he,hf]⟩

theorem Reg.sub (hf : Reg f) (hg : Reg g) : Reg fun x => f x - g x := by
  obtain ⟨p,hp,he⟩ := hf
  obtain ⟨q,hq,hf⟩ := hg
  exact ⟨fun k => p k - q k,fun k n h => by rw [_root_.map_sub,_root_.map_sub,hp k n h,hq k n h],
    fun k x => by rw [_root_.map_sub,_root_.map_sub,_root_.map_sub,he,hf]⟩


theorem Near.right_inv {p : R[X]} (hp : Near p) (k : ℕ) :
    ∃ q : R[X], (C 2)^k ∣ p.comp q - X := by
  obtain ⟨g,rfl⟩ := hp.form
  induction k with
  | zero => exact ⟨X, by rw [pow_zero]; apply one_dvd⟩
  | succ k ih =>
    obtain ⟨q,hq⟩ := ih
    rw [add_comp,X_comp,mul_comp,C_comp] at hq
    let w := X - C 2 * g.comp q
    refine ⟨w, ?_⟩
    rw [add_comp,X_comp,mul_comp,C_comp,pow_succ',
      show w + C 2 * g.comp w - X = C 2 * (g.comp w - g.comp q) by unfold w; ring]
    apply mul_dvd_mul_left
    have hh := sub_dvd_eval_sub w q (g.map C)
    rw [eval_map,eval_map] at hh
    refine dvd_trans ?_ hh
    rw [dvd_sub_comm,show q - w = q + C 2 * g.comp q - X by unfold w; ring]
    exact hq

theorem inv_coh {p q p' q' : R[X]} {k : ℕ}
    (h : p.map (red k) = p'.map (red k))
    (h1 : C 2 ^ k ∣ q.comp p - X) (h2 : C 2 ^ k ∣ p'.comp q' - X) :
    q.map (red k) = q'.map (red k) := by
  have a := eq_mod h1
  have b := eq_mod h2
  rw [map_comp,h,map_X] at a
  rw [map_comp,map_X] at b
  simpa only [comp_assoc,b,comp_X,X_comp] using congrArg (fun t => t.comp (q'.map (red k))) a

def Nice (h : R → R) : Prop :=
  ∀ {σ : Type} {g : (σ → R) → R}, Reg g → Reg fun x => h (g x)

theorem nice_of {h : R → R} (p : ℕ → R[X])
    (hp : ∀ k n, k ≤ n → (p k).map (red k) = (p n).map (red k))
    (he : ∀ k x, red k ((p k).eval x) = red k (h x)) : Nice h := by
  intro σ g hg
  obtain ⟨q,hq,hg⟩ := hg
  refine ⟨fun k => (p k).eval₂ MvPolynomial.C (q k),?_,?_⟩
  · intro k n hkn
    rw [hom_eval₂,hom_eval₂,hq _ _ hkn]
    have eq : (MvPolynomial.map (σ := σ) (red k)).comp MvPolynomial.C =
        MvPolynomial.C.comp (red k) := by ext; simp
    rw [eq,← eval₂_map, hp k n hkn,eval₂_map]
  · intro k x
    have eq : (MvPolynomial.eval x).comp MvPolynomial.C = RingHom.id R := by ext; simp
    rw [hom_eval₂,eq,eval₂_id,← eval₂_at_apply,hg,eval₂_at_apply,he]

theorem Series.nice {h : R → R} (hh : Series h) : Nice h := by
  obtain ⟨p,_,hp,he⟩ := hh
  exact nice_of p (fun k n e => eq_mod (hp k n e)) he

theorem Series.inv_nice {h : R ≃ₜ R} (hh : Series h) : Nice h.symm := by
  obtain ⟨p,hp,hc,he⟩ := hh
  choose q hq using fun k => (hp k).inverse k
  choose r hr using fun k => (hp k).right_inv k
  refine nice_of q (fun k n le =>
    (inv_coh (eq_mod (hc k n le)) (hq k) ((pow_dvd_pow _ le).trans (hr n))).trans
      (inv_coh rfl ((pow_dvd_pow _ le).trans (hq n)) ((pow_dvd_pow _ le).trans (hr n))).symm) ?_
  intro k x
  have aux := he k (h.symm x)
  rw [Homeomorph.apply_symm_apply] at aux
  have ha := congrArg (fun w => eval (red k (h.symm x)) w) (eq_mod (hq k))
  simp only [eval_map,eval₂_at_apply,eval_comp,eval_X] at ha
  rw [← eval₂_at_apply,← aux,eval₂_at_apply,ha]
end CDH
end

section
open Filter Topology Polynomial

namespace CDH
open PadicInt

theorem dvd_norm {a b : R} : a ∣ b ↔ ‖b‖ ≤ ‖a‖ := by
  by_cases ha : a = 0
  · simp [ha]
  rw [norm_eq_zpow_neg_valuation ha,norm_le_pow_iff_mem_span_pow,Ideal.mem_span_singleton]
  nth_rw 1 [unitCoeff_spec ha]
  exact (isUnit_iff_exists_inv.mp (unitCoeff ha).isUnit).elim fun c hc => by
    constructor
    · exact dvd_trans (dvd_mul_left _ _)
    · rintro ⟨r,hr⟩
      exact ⟨c*r,by rw [hr]; linear_combination - ((2:R)^a.valuation * r) * hc⟩

theorem Near.onto {p : R[X]} (hp : Near p) (e : R) : ∃ x, p.eval x = e := by
  obtain ⟨q,rfl⟩ := hp.form
  let f (x : R) := e - 2*q.eval x
  have hc : ContractingWith (1/2) f := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [dist_eq_norm,dist_eq_norm,show f x - f y = 2*(q.eval y - q.eval x) by unfold f;ring,
      norm_mul,show ‖(2:R)‖ = 1/2 by simpa [one_div] using norm_p (p := 2)]
    have hb := dvd_norm.mp (sub_dvd_eval_sub y x q)
    rw [norm_sub_rev y x] at hb
    push_cast
    exact mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 1/2)
  refine ⟨hc.fixedPoint f,?_⟩
  rw [eval_add,eval_X,eval_mul,eval_C,← eq_sub_iff_add_eq]
  exact hc.fixedPoint_isFixedPt.symm

variable {D E : Set R}

structure Stage (D E : Set R) where
  p : R[X]
  q : R[X]
  hp : Near p
  matchAt : ∀ x, q.eval x = 0 → x ∈ D ∧ p.eval x ∈ E

namespace Stage
def Ext (s t : Stage D E) : Prop := C 2 * s.q ∣ t.p - s.p ∧ s.q ∣ t.q

variable {s t w : Stage D E}
theorem Ext.trans (h : s.Ext t) (h' : t.Ext w) : s.Ext w := by
  refine ⟨?_,h.2.trans h'.2⟩
  rw [show w.p - s.p = (w.p - t.p)+(t.p - s.p) by ring]
  exact dvd_add ((mul_dvd_mul_left _ h.2).trans h'.1) h.1

theorem Ext.keeps (h : s.Ext t) {x : R} (hx : s.q.eval x = 0) :
    t.q.eval x = 0 ∧ t.p.eval x = s.p.eval x := by
  have a := eval_dvd (x := x) h.1
  have b := eval_dvd (x := x) h.2
  rw [eval_mul,hx,mul_zero,zero_dvd_iff,eval_sub,sub_eq_zero] at a
  rw [hx,zero_dvd_iff] at b
  exact ⟨b,a⟩

theorem fill (s : Stage D E) {d e : R} (hd : d ∈ D) (he : e ∈ E)
    (h : 2*s.q.eval d ∣ e - s.p.eval d) :
    ∃ t, s.Ext t ∧ t.q.eval d = 0 ∧ t.p.eval d = e := by
  obtain ⟨r,hr⟩ := h
  let p := s.p + C 2 * s.q * C r
  let q := s.q * (X - C d)
  have heq : p.eval d = e := by
    unfold p
    rw [eval_add,eval_mul,eval_mul,eval_C,eval_C,← hr]; ring
  have hp : Near p := by
    unfold Near p
    rw [add_sub_right_comm]
    exact dvd_add s.hp (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have hq : ∀ x, q.eval x = 0 → x ∈ D ∧ p.eval x ∈ E := by
    intro x hx
    dsimp [q] at hx
    rw [eval_mul,eval_sub,eval_X,eval_C,mul_eq_zero,sub_eq_zero] at hx
    rcases hx with hx|rfl
    · unfold p
      rw [eval_add,eval_mul,eval_mul,hx,mul_zero,zero_mul,add_zero]
      exact s.matchAt _ hx
    · exact ⟨hd,heq ▸ he⟩
  exact ⟨⟨p,q,hp,hq⟩,⟨show C 2*s.q ∣ p-s.p by unfold p; rw [add_sub_cancel_left]; exact dvd_mul_right _ _,
    dvd_mul_right _ _⟩,show q.eval d = 0 by simp [q],heq⟩


theorem forth (s : Stage D E) (hE : Dense E) {d : R} (hd : d ∈ D) :
    ∃ t, s.Ext t ∧ t.q.eval d = 0 := by
  by_cases hx : s.q.eval d = 0
  · exact ⟨s,⟨by simp,dvd_refl _⟩,hx⟩
  obtain ⟨e,he,h⟩ := hE.exists_mem_open
    (Metric.isOpen_ball (x := s.p.eval d) (ε := ‖2*s.q.eval d‖))
    ⟨_, Metric.mem_ball_self (norm_pos_iff.mpr (mul_ne_zero two_ne_zero hx))⟩
  rw [Metric.mem_ball,dist_eq_norm] at h
  obtain ⟨t,ht,ht',_⟩ := s.fill hd he (dvd_norm.mpr h.le)
  exact ⟨t,ht,ht'⟩

def Hit (s : Stage D E) (e : R) := ∃ x, s.q.eval x = 0 ∧ s.p.eval x = e

theorem back (s : Stage D E) (hD : Dense D) {e : R} (he : e ∈ E) :
    ∃ t, s.Ext t ∧ t.Hit e := by
  obtain ⟨x,hx⟩ := s.hp.onto e
  by_cases hz : s.q.eval x = 0
  · exact ⟨s,⟨by simp,dvd_refl _⟩,x,hz,hx⟩
  have hop : IsOpen {a : R | ‖e-s.p.eval a‖ < ‖2*s.q.eval a‖} :=
    isOpen_lt (continuous_const.sub s.p.continuous).norm (continuous_const.mul s.q.continuous).norm
  have hlt : ‖e-s.p.eval x‖ < ‖2*s.q.eval x‖ := by
    rw [hx,sub_self,norm_zero]
    exact norm_pos_iff.mpr (mul_ne_zero two_ne_zero hz)
  obtain ⟨d,hd,h⟩ := hD.exists_mem_open hop ⟨x,hlt⟩
  obtain ⟨t,ht,ht',he'⟩ := s.fill hd he (dvd_norm.mpr (le_of_lt h))
  exact ⟨t,ht,d,ht',he'⟩

def Next (s : Stage D E) (k : ℕ) (d e : R) (t : Bool → Stage D E) : Prop :=
  (∀ b, s.Ext (t b) ∧ C 2 * s.q ∣ (t b).q ∧ (t b).q.eval d = 0 ∧ (t b).Hit e) ∧
  (t true).q = (t false).q ∧ (t true).p = (t false).p + (t false).q ∧
  strong k (t false).q

theorem split_step (s : Stage D E) (hD : Dense D) (hE : Dense E) {d e : R}
    (hd : d ∈ D) (he : e ∈ E) {k : ℕ} (hk : 0 < k) : ∃ t, s.Next k d e t := by
  obtain ⟨a,ha,ha'⟩ := s.forth hE hd
  obtain ⟨b,hb,x,hx,he'⟩ := a.back hD he
  obtain ⟨q,hq,hz,hs⟩ := perturb hk b.q
  have h2 := (dvd_mul_right _ _).trans hq
  have h (r : R[X]) (hr : q ∣ r) : Near (b.p + r) := by
    unfold Near
    rw [add_sub_right_comm]
    exact dvd_add b.hp (h2.trans hr)
  have heq (r : R[X]) (hr : q ∣ r) (y : R) (hy : q.eval y = 0) :
      (b.p+r).eval y = b.p.eval y := by
    have hu := eval_dvd (x := y) hr
    rw [hy,zero_dvd_iff] at hu
    rw [eval_add,hu,add_zero]
  let t (r : R[X]) (hr : q ∣ r) : Stage D E :=
    ⟨b.p+r,q,h r hr,fun y hy => by rw [heq r hr y hy]; exact b.matchAt y ((hz y).mp hy)⟩
  have ht (r : R[X]) (hr : q ∣ r) : s.Ext (t r hr) ∧ C 2*s.q ∣ (t r hr).q ∧
      (t r hr).q.eval d = 0 ∧ (t r hr).Hit e := by
    refine ⟨(ha.trans hb).trans ⟨?_,(dvd_mul_left _ _).trans hq⟩,
      (mul_dvd_mul_left _ (ha.trans hb).2).trans hq,
      (hz _).mpr (hb.keeps ha').1,x,(hz _).mpr hx,(heq _ hr _ ((hz _).mpr hx)).trans he'⟩
    change C 2*b.q ∣ b.p + r - b.p
    rw [add_sub_cancel_left]
    exact hq.trans hr
  refine ⟨fun i => if i then t q (dvd_refl _) else t 0 (dvd_zero _),?_,rfl,?_,hs⟩
  · intro i
    cases i
    · exact ht _ (dvd_zero _)
    · exact ht _ (dvd_refl _)
  · change b.p + q = b.p + 0 + q
    rw [add_zero]
end Stage
end CDH
end

section
open Filter Topology Polynomial

namespace CDH
open PadicInt

theorem small_two {ε : ℝ} (he : 0 < ε) : ∃ k : ℕ, ‖(2:R)^k‖ < ε := by
  simp only [norm_pow]
  exact ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (2:R))
    (by rw [show ‖(2:R)‖ = 1/2 by simpa [one_div] using norm_p (p := 2)]; norm_num)).eventually
    (gt_mem_nhds he)).exists

theorem Series.cont_inj {f : R → R} (hf : Series f) : Continuous f ∧ Function.Injective f := by
  obtain ⟨p,hp,_,he⟩ := hf
  constructor
  · rw [Metric.continuous_iff]
    intro x ε hε
    obtain ⟨k,hk⟩ := small_two hε
    refine ⟨‖(2:R)^k‖,norm_pos_iff.mpr (pow_ne_zero _ two_ne_zero),fun y hy => ?_⟩
    rw [dist_eq_norm] at hy ⊢
    refine lt_of_le_of_lt (dvd_norm.mp ?_) hk
    rw [← reduce_dvd,map_sub,← he,← he,← map_sub,reduce_dvd]
    exact (dvd_norm.mpr hy.le).trans (sub_dvd_eval_sub y x _)
  · intro x y heq
    apply red_all
    intro k
    obtain ⟨q,hq⟩ := (hp k).inverse k
    have hh (z : R) : red k z = q.eval₂ (red k) (red k (f z)) := by
      have h := congrArg (fun w => eval (red k z) w) (eq_mod hq)
      simp only [eval_map,eval₂_at_apply,eval_comp,eval_X] at h
      rw [← he,eval₂_at_apply,h]
    rw [hh x,hh y,heq]

variable {D E : Set R}
namespace Stage

def Limit (s : ℕ → Stage D E) (f : R → R) : Prop :=
  ∀ n x, 2 * (s n).q.eval x ∣ f x - (s n).p.eval x

theorem take_limit {s : ℕ → Stage D E}
    (h : ∀ n, (s n).Ext (s (n+1)) ∧ C 2*(s n).q ∣ (s (n+1)).q)
    (hd : ∀ x ∈ D, ∃ n, (s n).q.eval x = 0)
    (he : ∀ y ∈ E, ∃ n, (s n).Hit y) (hE : Dense E) :
    ∃ f : R ≃ₜ R, Limit s f ∧ Series f ∧ f '' D = E := by
  have hex (x : R) : ∃ y : R, ∀ n, 2 * (s n).q.eval x ∣ y - (s n).p.eval x := by
    let T (n : ℕ) := {y : R | 2 * (s n).q.eval x ∣ y - (s n).p.eval x}
    have hc (n : ℕ) : IsClosed (T n) := by
      simp only [T,dvd_norm]
      exact isClosed_le (continuous_id.sub continuous_const).norm continuous_const
    have hne (n : ℕ) : (T n).Nonempty :=
      ⟨(s n).p.eval x, by simp [T]⟩
    have hm (n : ℕ) : T (n+1) ⊆ T n := by
      intro y hy
      have hh := eval_dvd (x := x) (h n).1.1
      rw [eval_mul,eval_C,eval_sub] at hh
      have ha := mul_dvd_mul_left (2:R) (eval_dvd (x := x) (h n).1.2)
      have := dvd_add (ha.trans hy) hh
      rwa [sub_add_sub_cancel] at this
    obtain ⟨y,hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T hm hne
      (hc 0).isCompact hc
    exact ⟨y,Set.mem_iInter.mp hy⟩
  choose f hf using hex
  have hq (n : ℕ) : C 2 ^ n ∣ (s n).q := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ']; exact (mul_dvd_mul_left _ ih).trans (h n).2
  have hs : Series f := by
    refine ⟨fun n => (s n).p,fun n => (s n).hp,?_,?_⟩
    · intro k n hkn
      induction n,hkn using Nat.le_induction with
      | base => simp
      | succ n hn ih =>
        rw [← sub_add_sub_cancel (s k).p (s n).p]
        exact dvd_add ih (dvd_sub_comm.mp (((pow_dvd_pow _ hn).trans (hq n)).trans
          ((dvd_mul_left _ _).trans (h n).1.1)))
    · intro k x
      have ha := eval_dvd (x := x) (hq k)
      rw [eval_pow,eval_C] at ha
      rw [eq_comm,← sub_eq_zero,← map_sub,reduce_dvd]
      exact ha.trans ((dvd_mul_left _ _).trans (hf x k))
  have hm (n : ℕ) (x : R) (hx : (s n).q.eval x = 0) : f x = (s n).p.eval x := by
    have := hf x n
    rwa [hx,mul_zero,zero_dvd_iff,sub_eq_zero] at this
  have him : f '' D = E := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨n,hn⟩ := hd x hx
      rw [hm n x hn]
      exact ((s n).matchAt x hn).2
    · intro hy
      obtain ⟨n,x,hx,rfl⟩ := he y hy
      exact ⟨x,((s n).matchAt x hx).1,hm n x hx⟩
  have hf' := hs.cont_inj
  have hr : Set.range f = Set.univ := by
    apply Set.eq_univ_of_univ_subset
    rw [← hE.closure_eq,← him]
    exact closure_minimal (Set.image_subset_range _ _) (isCompact_range hf'.1).isClosed
  let e := Equiv.ofBijective f ⟨hf'.2,Set.range_eq_univ.mp hr⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := e) hf'.1, fun n x => hf x n, hs, him⟩
end Stage

theorem val_dif {x y a b q : R}
    (h : b = a + q) (hq : q ≠ 0) (hx : 2*q ∣ x-a) (hy : 2*q ∣ y-b) :
    (y-x).valuation = q.valuation := by
  obtain ⟨r,hr⟩ := dvd_sub hy hx
  have he : y - x = q + 2*q*r := by rw [← hr,h]; ring
  rw [he]
  apply (val_low hq _).2
  by_cases hn : r = 0
  · exact Or.inl (by rw [hn,mul_zero])
  right
  rw [valuation_mul (mul_ne_zero two_ne_zero hq) hn,valuation_mul two_ne_zero hq,val_two]
  omega

theorem rev_dif (x y : R) : (x-y).valuation = (y-x).valuation := by
  have hh : ∀ n : ℕ, (2:R)^n ∣ x-y ↔ (2:R)^n ∣ y-x := fun _ => dvd_sub_comm
  by_cases h : x = y
  · rw [h]
  simp only [← reduce_dvd,rz (sub_ne_zero.mpr h),rz (sub_ne_zero.mpr (Ne.symm h))] at hh
  exact le_antisymm ((hh _).mp le_rfl) ((hh _).mpr le_rfl)

abbrev Bits := ℕ → Bool
def Agree (m : ℕ) (u v : Bits) : Prop := ∀ i < m, u i = v i

structure Family (D E : Set R) where
  F : Bits → R ≃ₜ R
  ser : ∀ t, Series (F t)
  im : ∀ t, (F t) '' D = E
  test : ∀ (u v : Bits) (m : ℕ), u ≠ v → Agree m u v →
    ∃ k ≥ m, ∀ (ι : Type) [Fintype ι] (z : ι → R), (∀ i, z i ∉ D) →
      Function.Injective (fun i => red k (z i)) →
      Tests k (fun i => F v (z i) - F u (z i))

theorem make_family (hD : Dense D) (hE : Dense E) (hd : D.Countable) (he : E.Countable) :
    Nonempty (Family D E) := by
  classical
  obtain ⟨d,hde⟩ := hd.exists_eq_range hD.nonempty
  obtain ⟨e,hee⟩ := he.exists_eq_range hE.nonempty
  choose T hT using fun (n : ℕ) (s : Stage D E) => s.split_step hD hE
    (show d n ∈ D by rw [hde]; exact Set.mem_range_self _)
    (show e n ∈ E by rw [hee]; exact Set.mem_range_self _) (Nat.succ_pos n)
  let a : Stage D E := ⟨X,1,by simp [Near],by simp⟩
  let s (t : Bits) : ℕ → Stage D E := Nat.rec a (fun n b => T n b (t n))
  have hs (t : Bits) (n : ℕ) : s t (n+1) = T n (s t n) (t n) := rfl
  have ht (t : Bits) := Stage.take_limit (s := s t)
    (fun n => ⟨((hT n (s t n)).1 (t n)).1,((hT n (s t n)).1 (t n)).2.1⟩)
    (fun x hx => by
      rw [hde] at hx
      obtain ⟨n,rfl⟩ := hx
      exact ⟨n+1,((hT n (s t n)).1 (t n)).2.2.1⟩)
    (fun y hy => by
      rw [hee] at hy
      obtain ⟨n,rfl⟩ := hy
      exact ⟨n+1,((hT n (s t n)).1 (t n)).2.2.2⟩) hE
  choose F hF using ht
  refine ⟨F,fun t => (hF t).2.1,fun t => (hF t).2.2,?_⟩
  intro u v m hne hag
  have ex := Function.ne_iff.mp hne
  let n := Nat.find ex
  have hne' : u n ≠ v n := Nat.find_spec ex
  have hsn : s u n = s v n := by
    have hh (j : ℕ) (hj : j ≤ n) : s u j = s v j := by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [hs,hs,ih (by omega),not_ne_iff.mp (Nat.find_min ex (show j < n from hj))]
    exact hh n le_rfl
  have hmn : m ≤ n := le_of_not_gt fun h => hne' (hag n h)
  refine ⟨n+1,by omega,?_⟩
  intro ι _ z hz hi
  obtain ⟨_,hq,hp,hstr⟩ := hT n (s v n)
  have hn (i) : (T n (s v n) false).q.eval (z i) ≠ 0 :=
    fun h => hz i (((T n (s v n) false).matchAt _ h).1)
  apply hstr ι z _ hi hn
  intro i
  have hu := (hF u).1 (n+1) (z i)
  have hv := (hF v).1 (n+1) (z i)
  rw [hs,hsn] at hu
  rw [hs] at hv
  have hadd := congrArg (eval (z i)) hp
  rw [eval_add] at hadd
  cases h1 : u n <;> cases h2 : v n <;> rw [h1,h2] at hne'
  · contradiction
  · rw [h1] at hu
    rw [h2,hq] at hv
    exact val_dif hadd (hn i) hu hv
  · rw [h1,hq] at hu
    rw [h2] at hv
    rw [rev_dif]
    exact val_dif hadd (hn i) hv hu
  · contradiction
end CDH
end

section
open Filter Topology Polynomial

namespace CDH
open PadicInt

theorem Reg.rename {ι κ : Type} {f : (ι → R) → R} (hf : Reg f) (j : ι → κ) :
    Reg (fun x : κ → R => f (x ∘ j)) := by
  obtain ⟨p,hp,he⟩ := hf
  exact ⟨fun k => MvPolynomial.rename j (p k),
    fun k n h => by rw [MvPolynomial.map_rename,MvPolynomial.map_rename,hp k n h],
    fun k x => by rw [MvPolynomial.eval_rename,he]⟩

theorem thin {X I : Type} {S : Set X} (h : ¬ S.Countable) (P : I → X → Prop)
    [Countable I] (hp : ∀ x ∈ S, ∃ i, P i x) : ∃ i, ¬ {x ∈ S | P i x}.Countable := by
  by_contra! h'
  apply h
  refine (Set.countable_iUnion h').mono ?_
  intro x hx
  obtain ⟨i,hi⟩ := hp x hx
  exact Set.mem_iUnion.mpr ⟨i,hx,hi⟩

variable {D E H : Set R} {A : Family D E}

structure Chart (A : Family D E) (H : Set R) where
  U : Set Bits
  big : ¬ U.Countable
  I : Type
  fin : Fintype I
  z : I → Bits → R
  off : ∀ i t, t ∈ U → z i t ∉ D
  sep : ∀ t ∈ U, Function.Injective (fun i => z i t)
  base : Bits → I → R
  known : ∀ i t, ∃ f g : (I → R) → R, Reg f ∧ Reg g ∧ f (base t) ∈ H ∧ g (base t) ∈ H ∧
    ∀ v ∈ U, let e := fun j => A.F v (z j v) - A.F t (z j v)
             f e = z i v ∧ g e = A.F v (z i v)

namespace Chart
variable {c d e : Chart A H} {f g : Bits → R}
def err (c : Chart A H) (t v : Bits) : c.I → R :=
  fun i => A.F v (c.z i v) - A.F t (c.z i v)

def Has (c : Chart A H) (f : Bits → R) : Prop :=
  ∀ t, ∃ w : (c.I → R) → R, Reg w ∧ w (c.base t) ∈ H ∧ ∀ v ∈ c.U, w (c.err t v) = f v

def Ref (d c : Chart A H) : Prop := d.U ⊆ c.U ∧ ∀ ⦃f⦄, c.Has f → d.Has f

theorem Ref.trans (hd : d.Ref c) (he : e.Ref d) : e.Ref c :=
  ⟨he.1.trans hd.1,fun _ hf => he.2 (hd.2 hf)⟩
theorem refl (c : Chart A H) : c.Ref c := ⟨Set.Subset.rfl,fun _ h => h⟩

theorem const (c : Chart A H) {a : R} (ha : a ∈ H) : c.Has (fun _ => a) :=
  fun _ => ⟨_,Reg.const a,ha,fun _ _ => rfl⟩

theorem Has.eq (hf : c.Has f) (h : ∀ t ∈ c.U, f t = g t) : c.Has g := by
  intro t
  obtain ⟨w,hw,hh,he⟩ := hf t
  exact ⟨_,hw,hh,fun v hv => (he v hv).trans (h v hv)⟩

def res (c : Chart A H) (S : Set Bits) (h : S ⊆ c.U) (hb : ¬ S.Countable) : Chart A H where
  U := S
  big := hb
  I := c.I
  fin := c.fin
  z := c.z
  off i t ht := c.off _ _ (h ht)
  sep t ht := c.sep _ (h ht)
  base := c.base
  known i t := by
    obtain ⟨f,g,hf,hg,hf',hg',he⟩ := c.known i t
    exact ⟨f,g,hf,hg,hf',hg',fun v hv => he v (h hv)⟩

theorem res_ref (c : Chart A H) {S : Set Bits} (h : S ⊆ c.U) (hb : ¬ S.Countable) :
    (c.res S h hb).Ref c := by
  refine ⟨h,fun f hf t => ?_⟩
  obtain ⟨w,hw,hh,he⟩ := hf t
  exact ⟨w,hw,hh,fun v hv => he v (h hv)⟩

theorem pair (c : Chart A H) (i : c.I) :
    c.Has (c.z i) ∧ c.Has (fun v => A.F v (c.z i v)) := by
  constructor <;> intro t <;> obtain ⟨f,g,hf,hg,hf',hg',he⟩ := c.known i t
  · exact ⟨f,hf,hf',fun v hv => (he v hv).1⟩
  · exact ⟨g,hg,hg',fun v hv => (he v hv).2⟩


theorem fresh (c : Chart A H) (h0 : (0:R) ∈ H) (a b : Bits → R)
    (hab : ∀ t, A.F t (a t) = b t) (ht : c.Has a ∨ c.Has b)
    (hoff : ∀ t ∈ c.U, a t ∉ D) (hne : ∀ t ∈ c.U, ∀ i, a t ≠ c.z i t) :
    ∃ d : Chart A H, d.Ref c ∧ d.Has a ∧ d.Has b := by
  let z : Option c.I → Bits → R := fun i => i.elim a c.z
  let er (t v : Bits) : Option c.I → R := fun i => A.F v (z i v) - A.F t (z i v)
  let ext (t : Bits) (r : R) : Option c.I → R := fun i => i.elim r (c.base t)
  have ex (t : Bits) : ∃ r : R, ∃ f g : (Option c.I → R) → R,
      Reg f ∧ Reg g ∧ f (ext t r) ∈ H ∧ g (ext t r) ∈ H ∧
        ∀ v ∈ c.U, f (er t v) = a v ∧ g (er t v) = b v := by
    rcases ht with ha|hb
    · obtain ⟨w,hw,hh,he⟩ := ha t
      have hw' := hw.rename (κ := Option c.I) some
      refine ⟨-A.F t (w (c.base t)),_,_,hw',((A.ser t).nice hw').add (Reg.proj none),hh,?_,?_⟩
      · change A.F t (w (c.base t)) + -A.F t (w (c.base t)) ∈ H
        rwa [add_neg_cancel]
      · intro v hv
        refine ⟨he v hv,?_⟩
        change A.F t (w (c.err t v)) + (A.F v (a v) - A.F t (a v)) = b v
        rw [he v hv,hab v]; ring
    · obtain ⟨w,hw,hh,he⟩ := hb t
      have hw' := hw.rename (κ := Option c.I) some
      refine ⟨w (c.base t) - A.F t 0,_,_,(A.ser t).inv_nice
        (hw'.sub (Reg.proj none)),hw',?_,hh,?_⟩
      · change (A.F t).symm (w (c.base t) - (w (c.base t) - A.F t 0)) ∈ H
        rwa [sub_sub_cancel,Homeomorph.symm_apply_apply]
      · intro v hv
        refine ⟨?_,he v hv⟩
        change (A.F t).symm (w (c.err t v) - (A.F v (a v) - A.F t (a v))) = a v
        rw [he v hv,hab v,sub_sub_cancel,Homeomorph.symm_apply_apply]
  choose r f g hr using ex
  have hz : ∀ t ∈ c.U, Function.Injective (fun i => z i t) := by
    intro t ht i j h
    cases i <;> cases j
    · rfl
    · exact (hne _ ht _ h).elim
    · exact (hne _ ht _ h.symm).elim
    · exact congrArg some (c.sep t ht h)
  let d : Chart A H := {
    U := c.U
    big := c.big
    I := Option c.I
    fin := by letI := c.fin; infer_instance
    z := z
    off := by
      rintro (_|i)
      · exact hoff
      · exact c.off i
    sep := hz
    base := fun t => ext t (r t)
    known := by
      rintro (_|i) t
      · obtain ⟨hf,hg,hf',hg',he⟩ := hr t
        exact ⟨_,_,hf,hg,hf',hg',fun v hv => ⟨(he v hv).1, (he v hv).2.trans (hab v).symm⟩⟩
      · obtain ⟨p,q,hp,hq,hp',hq',he⟩ := c.known i t
        exact ⟨_,_,hp.rename some,hq.rename some,hp',hq',he⟩ }
  refine ⟨d,⟨Set.Subset.rfl,fun x hx t => ?_⟩,(d.pair none).1,
    (d.pair none).2.eq fun v _ => hab v⟩
  obtain ⟨w,hw,hh,he⟩ := hx t
  exact ⟨_,hw.rename some,hh,he⟩


theorem step (c : Chart A H) (h0 : (0:R) ∈ H) (hd : D.Countable)
    (hD : D ⊆ H) (hE : E ⊆ H) (a b : Bits → R)
    (hab : ∀ t, A.F t (a t) = b t) (ht : c.Has a ∨ c.Has b) :
    ∃ d : Chart A H, d.Ref c ∧ d.Has a ∧ d.Has b := by
  classical
  let := c.fin
  let : Countable D := hd
  let P : Option (D ⊕ c.I) → Bits → Prop
    | none => fun t => a t ∉ D ∧ ∀ i, a t ≠ c.z i t
    | some (.inl r) => fun t => a t = r
    | some (.inr i) => fun t => a t = c.z i t
  have hp (t) (_ : t ∈ c.U) : ∃ i, P i t := by
    by_cases h : a t ∈ D
    · exact ⟨some (.inl ⟨a t,h⟩),rfl⟩
    by_cases hi : ∃ i, a t = c.z i t
    · obtain ⟨i,hi⟩ := hi
      exact ⟨some (.inr i),hi⟩
    exact ⟨none,h,not_exists.mp hi⟩
  obtain ⟨i,hi⟩ := thin c.big P hp
  let w := c.res _ (Set.sep_subset _ _) hi
  have hw : w.Ref c := c.res_ref _ _
  have cond : ∀ t ∈ w.U, P i t := fun _ h => h.2
  revert cond
  generalize i = j
  rintro h
  cases j with
  | none =>
    obtain ⟨d,h1,ha,hb⟩ := w.fresh h0 a b hab (ht.imp (fun h => hw.2 h) (fun h => hw.2 h))
      (fun t ht => (h t ht).1) (fun t ht => (h t ht).2)
    exact ⟨d,hw.trans h1,ha,hb⟩
  | some j =>
    cases j with
    | inl r =>
      let : Countable E := by
        rw [← A.im (fun _ => false)]
        exact hd.image _
      have hbt (t) (ht : t ∈ w.U) : b t ∈ E := by
        have ha : a t = r := h t ht
        rw [← A.im t,← hab t,ha]
        exact Set.mem_image_of_mem _ r.property
      obtain ⟨e,he⟩ := thin w.big (fun e : E => fun t => b t = e)
        (fun t ht => ⟨⟨b t,hbt t ht⟩,rfl⟩)
      let d := w.res _ (Set.sep_subset _ _) he
      have hh : d.Ref w := w.res_ref _ _
      exact ⟨d,hw.trans hh,(d.const (hD r.property)).eq fun t ht => (h t (hh.1 ht)).symm,
        (d.const (hE e.property)).eq fun t ht => ht.2.symm⟩
    | inr i =>
      refine ⟨w,hw,(hw.2 (c.pair i).1).eq (fun t ht => (h t ht).symm),
        (hw.2 (c.pair i).2).eq fun t ht => ?_⟩
      rw [← hab t,show a t = c.z i t from h t ht]


end Chart

theorem cluster {X : Type} {S : Set X} (h : ¬ S.Countable) {Y : ℕ → Type}
    [∀ n, Countable (Y n)] (p : ∀ n : ℕ, X → Y n) :
    ∃ x ∈ S, ∀ n, ∃ y ∈ S, x ≠ y ∧ p n x = p n y := by
  by_contra! h'
  obtain ⟨⟨n,y⟩,hy⟩ := thin h (fun i : Σ n, Y n => fun x =>
    p i.1 x = i.2 ∧ ∀ z ∈ S, x ≠ z → p i.1 x ≠ p i.1 z) (fun x hx => by
      obtain ⟨n,hn⟩ := h' x hx
      exact ⟨⟨n,p n x⟩,rfl,hn⟩)
  apply hy
  exact Set.Subsingleton.countable fun x hx z hz =>
    by_contra fun hn => hx.2.2 z hz.1 hn (hx.2.1.trans hz.2.1.symm)

theorem eventually_sep {ι : Type} [Fintype ι] {z : ι → R} (h : Function.Injective z) :
    ∀ᶠ n in atTop, Function.Injective (fun i => red n (z i)) := by
  suffices ∀ᶠ n in atTop, ∀ i j, red n (z i) = red n (z j) → i = j from
    this.mono fun _ hn i j => hn i j
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases he : i = j
  · exact Eventually.of_forall fun _ _ => he
  have hn := mt red_all (h.ne he)
  obtain ⟨k,hk⟩ := not_forall.mp hn
  exact (eventually_ge_atTop k).mono fun _ hm e => (hk (red_down hm e)).elim

theorem eventually_fits {ι : Type} [Fintype ι] (S : Finset (Expn ι)) :
    ∀ᶠ k in atTop, ∀ d ∈ S, Fits k d := by
  refine S.eventually_all.mpr fun d _ => ?_
  exact (eventually_ge_atTop d.2).and (eventually_all.mpr fun i => eventually_ge_atTop (d.1 i))

theorem Chart.avoid {c : Chart A H} {f : Bits → R} (hf : c.Has f)
    {y : R} (hy : y ∉ H) (h : ∀ v ∈ c.U, f v = y) : False := by
  let := c.fin
  obtain ⟨m,hm⟩ := thin c.big (fun m t => Function.Injective (fun i => red m (c.z i t)))
    (fun t ht => (eventually_sep (c.sep t ht)).exists)
  obtain ⟨u,hu,hu'⟩ := cluster hm (Y := fun n => Fin n → Bool)
    (fun _ t i => t i.val)
  obtain ⟨w,hw,hh,he⟩ := hf u
  obtain ⟨S,hS⟩ := reg_test (hw.sub (Reg.const y)) ⟨c.base u,sub_ne_zero.mpr
    (by intro ht; exact hy (ht ▸ hh))⟩
  obtain ⟨n,hn⟩ := eventually_atTop.1 (eventually_fits S)
  obtain ⟨v,hv,hne,hag⟩ := hu' (max m n)
  obtain ⟨k,hk,ht⟩ := A.test u v (max m n) hne
    (fun i hi => congrFun hag ⟨i,hi⟩)
  have ht' : Tests k (c.err u v) :=
    ht _ (fun i => c.z i v) (fun i => c.off i v hv.1)
      (fun _ _ he => hv.2 (red_down (le_trans (le_max_left _ _) hk) he))
  exact hS _ ht'.1 (ht'.2.mono (hn k (le_trans (le_max_right _ _) hk)))
    (sub_eq_zero.mpr ((he v hv.1).trans (h v hv.1)))

def Reach (A : Family D E) (H : Set R) (f : Bits → R) : Prop :=
  ∀ c : Chart A H, ∃ d : Chart A H, d.Ref c ∧ d.Has f

theorem Reach.fibers {f : Bits → R} (hf : Reach A H f) {y : R} (hy : y ∉ H) :
    {t | f t = y}.Countable := by
  by_contra hn
  let c : Chart A H := {
    U := {t | f t = y}
    big := hn
    I := Empty
    fin := inferInstance
    z := Empty.elim
    off := fun i => i.elim
    sep := fun _ _ => Function.injective_of_subsingleton _
    base := fun _ => Empty.elim
    known := fun i => i.elim }
  obtain ⟨d,hd,hf'⟩ := hf c
  exact Chart.avoid hf' hy (fun v hv => hd.1 hv)

end CDH
end

section
open Filter Topology Cardinal
open scoped Cardinal

namespace CDH
variable {κ : Cardinal.{0}}
theorem union_bd {X : Type} (hk : ℵ₀ ≤ κ) {S T : Set X} (hs : #S ≤ κ) (ht : #T ≤ κ) :
    #(S ∪ T : Set X) ≤ κ :=
  (mk_union_le _ _).trans ((add_le_add hs ht).trans_eq (add_eq_self hk))

theorem ins_bd {X : Type} (hk : ℵ₀ ≤ κ) {a : X} {S : Set X} (hs : #S ≤ κ) :
    #(insert a S : Set X) ≤ κ :=
  mk_insert_le.trans ((add_le_add hs (one_le_aleph0.trans hk)).trans_eq (add_eq_self hk))

theorem bi_bd {X Y : Type} (hk : ℵ₀ ≤ κ) {S : Set X} (hS : #S ≤ κ)
    (F : X → Set Y) (h : ∀ i ∈ S, #(F i) ≤ κ) : #(⋃ i ∈ S, F i) ≤ κ := by
  refine (mk_biUnion_le F S).trans ((mul_le_mul' hS ?_).trans_eq (mul_eq_self hk))
  exact ciSup_le' fun i => h i i.2

theorem close_ops {X : Type} (hk : ℵ₀ ≤ κ) (S : Set X) (F : Set (X → X)) (b : X → X → X)
    (hS : #S ≤ κ) (hF : #F ≤ κ) (P : X → Prop)
    (ps : ∀ i ∈ S, P i) (pf : ∀ f ∈ F, ∀ i, P i → P (f i))
    (pb : ∀ i j, P i → P j → P (b i j)) :
    ∃ T : Set X, #T ≤ κ ∧ S ⊆ T ∧ (∀ i ∈ T, P i) ∧
      (∀ f ∈ F, ∀ i ∈ T, f i ∈ T) ∧ (∀ i ∈ T, ∀ j ∈ T, b i j ∈ T) := by
  let app : (X → X) → X → X := fun f x => f x
  let W : ℕ → Set X := Nat.rec S fun _ U => U ∪ Set.image2 app F U ∪ Set.image2 b U U
  have eq (n) : W (n+1) = W n ∪ Set.image2 app F (W n) ∪ Set.image2 b (W n) (W n) := rfl
  have hm : Monotone W := monotone_nat_of_le_succ fun n i hi => Or.inl (Or.inl hi)
  have hc (n : ℕ) : (Cardinal.mk ↥(W n)) ≤ κ := by
    induction n with
    | zero => exact hS
    | succ n ih =>
      rw [eq]
      exact union_bd hk (union_bd hk ih
        (mk_image2_le.trans ((mul_le_mul' hF ih).trans_eq (mul_eq_self hk))))
        (mk_image2_le.trans ((mul_le_mul' ih ih).trans_eq (mul_eq_self hk)))
  have hp (n) : ∀ i ∈ W n, P i := by
    induction n with
    | zero => exact ps
    | succ n ih =>
      rintro _ ((hi|⟨f,hf,i,hi,rfl⟩)|⟨i,hi,j,hj,rfl⟩)
      · exact ih _ hi
      · exact pf _ hf _ (ih _ hi)
      · exact pb _ _ (ih _ hi) (ih _ hj)
  refine ⟨⋃ n, W n,(mk_iUnion_le W).trans
    ((mul_le_mul' (mk_nat.le.trans hk) (ciSup_le' hc)).trans_eq (mul_eq_self hk)),
    Set.subset_iUnion W 0,?_,?_,?_⟩
  · intro i hi
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hi
    exact hp n _ hn
  · intro f hf i hi
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hi
    exact Set.mem_iUnion.mpr ⟨n+1,Or.inl (Or.inr ⟨f,hf,i,hn,rfl⟩)⟩
  · intro i hi j hj
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hi
    obtain ⟨m,hm'⟩ := Set.mem_iUnion.mp hj
    exact Set.mem_iUnion.mpr ⟨max n m + 1,Or.inr
      ⟨i,hm (le_max_left _ _) hn,j,hm (le_max_right _ _) hm',rfl⟩⟩

abbrev Acts := Set (R → R)
def Stable (S : Set R) (F : Acts) :=
  (∀ a ∈ S, ∀ b ∈ S, a - b ∈ S) ∧ ∀ g ∈ F, ∀ a ∈ S, g a ∈ S

theorem extend_ops {X : Type} (hk : ℵ₀ ≤ κ) (U : Set X) (hu : κ < #U)
    (Y : Set R) (hy : #Y ≤ κ) (S : Set (X → R)) (F : Set (X → R → R))
    (hS : #S ≤ κ) (hF : #F ≤ κ) (P : (X → R) → Prop)
    (ps : ∀ i ∈ S, P i) (pf : ∀ g ∈ F, ∀ i, P i → P (fun t => g t (i t)))
    (pb : ∀ i j, P i → P j → P (fun t => i t - j t))
    (hbad : ∀ i, P i → ∀ y ∈ Y, {t | i t = y}.Countable) :
    ∃ t ∈ U, ∃ T : Set R, #T ≤ κ ∧ Disjoint T Y ∧
      (∀ i ∈ S, i t ∈ T) ∧ Stable T ((fun g => g t) '' F) := by
  let act (g : X → R → R) (i : X → R) (t : X) := g t (i t)
  obtain ⟨W,hw,hs,hp,hg,hb⟩ := close_ops hk S (act '' F) (fun i j t => i t - j t)
    hS (mk_image_le.trans hF) P ps (by rintro _ ⟨g,hg,rfl⟩; exact pf _ hg) pb
  let B := ⋃ i ∈ W, ⋃ y ∈ Y, {t | i t = y}
  have hB : #B ≤ κ := bi_bd hk hw _ fun i hi => bi_bd hk hy _ fun y hy =>
    (mk_le_aleph0_iff.mpr (hbad _ (hp i hi) y hy)).trans hk
  obtain ⟨t,ht,ht'⟩ := Set.not_subset.mp (show ¬ U ⊆ B from
    fun h => hu.not_ge ((mk_le_mk_of_subset h).trans hB))
  refine ⟨t,ht,_,mk_image_le.trans hw,?_,fun i hi => Set.mem_image_of_mem _ (hs hi),?_,?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨i,hi,rfl⟩ hy
    exact ht' (Set.mem_iUnion₂.mpr ⟨i,hi,Set.mem_iUnion₂.mpr ⟨_,hy,rfl⟩⟩)
  · rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
    exact ⟨_,hb i hi j hj,rfl⟩
  · rintro _ ⟨g,hg',rfl⟩ _ ⟨i,hi,rfl⟩
    exact ⟨_,hg _ (Set.mem_image_of_mem act hg') i hi,rfl⟩


theorem Nice.fibers {f : R → R} (hf : Nice f) {y : R} (hy : f 0 ≠ y) :
    {z | f z = y}.Countable := by
  by_contra hn
  obtain ⟨x,_,hx⟩ := cluster hn (Y := Cells) (fun k => red k)
  have hh := (hf ((Reg.proj (ι := Unit) ()).add (Reg.const x))).sub (Reg.const y)
  obtain ⟨S,hS⟩ := reg_test hh ⟨fun _ => -x,by simpa using sub_ne_zero.mpr hy⟩
  obtain ⟨n,hs⟩ := (eventually_fits S).exists
  obtain ⟨z,hz,hne,he⟩ := hx (n+1)
  have hv : n+1 ≤ (z-x).valuation := by
    rwa [← rz (sub_ne_zero.mpr (Ne.symm hne)),map_sub,sub_eq_zero,eq_comm]
  refine hS (fun _ => z-x) (fun _ => by omega) ?_ ?_
  swap
  · simpa using sub_eq_zero.mpr (show f z = y from hz)
  intro a ha b hb heq
  have ha' := (hs a ha).1
  have hb' := (hs b hb).1
  simp only [wt,Fintype.sum_unique] at heq
  have hh := congrArg (· % (z-x).valuation) heq
  rw [Nat.add_mul_mod_self_right,Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt (by omega : a.2 < (z-x).valuation),
    Nat.mod_eq_of_lt (by omega : b.2 < (z-x).valuation)] at hh
  rw [hh] at heq
  exact Prod.ext (Finsupp.ext fun i => by
    cases i
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < (z-x).valuation) (Nat.add_left_cancel heq)) hh

theorem mk_bits : #Bits = 𝔠 := by
  rw [Bits,mk_arrow,mk_nat,mk_bool,lift_id,lift_id,two_power_aleph0]

structure World where
  H : Set R
  Y : Set R
  F : Acts
  zero : (0:R) ∈ H
  stab : Stable H F
  nice : ∀ g ∈ F, Nice g
  avoid : Disjoint H Y

namespace World

def Bound (w : World) (κ : Cardinal.{0}) := #w.H ≤ κ ∧ #w.Y ≤ κ ∧ #w.F ≤ κ
def Ext (w v : World) := w.H ⊆ v.H ∧ w.Y ⊆ v.Y ∧ w.F ⊆ v.F
variable {w v u : World}

theorem refl (w : World) : w.Ext w := ⟨Set.Subset.rfl,Set.Subset.rfl,Set.Subset.rfl⟩
theorem Ext.trans (h : w.Ext v) (g : v.Ext u) : w.Ext u :=
  ⟨h.1.trans g.1,h.2.1.trans g.2.1,h.2.2.trans g.2.2⟩

theorem enlarge (hk : ℵ₀ ≤ κ) (hw : w.Bound κ) (U : Set R) (hu : κ < #U) :
    ∃ v, w.Ext v ∧ v.Bound κ ∧ ∃ x ∈ U, x ∈ v.H := by
  let S := insert (id : R → R) ((fun x _ => x) '' w.H)
  let F : Set (R → R → R) := (fun g _ => g) '' w.F
  let P (f : R → R) := Nice f ∧ f 0 ∈ w.H
  have ps : ∀ i ∈ S, P i := by
    rintro _ (rfl|⟨x,hx,rfl⟩)
    · exact ⟨fun h => h,w.zero⟩
    · exact ⟨fun _ => Reg.const _,hx⟩
  have pf : ∀ g ∈ F, ∀ i, P i → P (fun t => g t (i t)) := by
    rintro _ ⟨g,hg,rfl⟩ i ⟨hi,hh⟩
    exact ⟨fun h => w.nice _ hg (hi h),w.stab.2 _ hg _ hh⟩
  have pb : ∀ i j, P i → P j → P (fun t => i t - j t) :=
    fun i j hi hj => ⟨fun h => (hi.1 h).sub (hj.1 h),w.stab.1 _ hi.2 _ hj.2⟩
  obtain ⟨x,hx,T,hT,ha,hs,hb⟩ := extend_ops hk U hu w.Y hw.2.1 S F
    (ins_bd hk (mk_image_le.trans hw.1)) (mk_image_le.trans hw.2.2) P ps pf pb
    (fun i hi y hy => Nice.fibers hi.1 (fun e => Set.disjoint_left.mp w.avoid hi.2 (e.symm ▸ hy)))
  have ht : w.H ⊆ T := fun a hh => hs (fun _ => a) (Or.inr ⟨_,hh,rfl⟩)
  have hh : Stable T w.F :=
    ⟨hb.1,fun g hg => hb.2 g ⟨fun _ => g,⟨g,hg,rfl⟩,rfl⟩⟩
  exact ⟨⟨T,w.Y,w.F,ht w.zero,hh,w.nice,ha⟩,⟨ht,Set.Subset.rfl,Set.Subset.rfl⟩,
    ⟨hT,hw.2⟩,x,hx,hs id (Set.mem_insert _ _)⟩


def Matched (w : World) (D E : Set R) :=
  (∃ x ∈ D ∪ E, x ∈ w.Y) ∨ ∃ h : R ≃ₜ R, (⇑h) ∈ w.F ∧ (⇑h.symm) ∈ w.F ∧ h '' D = E

theorem ban (hk : ℵ₀ ≤ κ) (hw : w.Bound κ) (x : R) (hx : x ∉ w.H) :
    ∃ v, w.Ext v ∧ v.Bound κ ∧ x ∈ v.Y := by
  have ha : Disjoint w.H (insert x w.Y) := by
    rw [Set.disjoint_left]
    rintro a h (rfl|ha)
    · exact hx h
    · exact Set.disjoint_left.mp w.avoid h ha
  exact ⟨⟨w.H,insert x w.Y,w.F,w.zero,w.stab,w.nice,ha⟩,
    ⟨Set.Subset.rfl,Set.subset_insert _ _,Set.Subset.rfl⟩,
    ⟨hw.1,ins_bd hk hw.2.1,hw.2.2⟩,Set.mem_insert _ _⟩

theorem matching (hk : ℵ₀ ≤ κ) (hc : κ < 𝔠) (hw : w.Bound κ)
    {D E : Set R} (hD : Dense D) (hE : Dense E) (hd : D.Countable) (he : E.Countable) :
    ∃ v, w.Ext v ∧ v.Bound κ ∧ v.Matched D E := by
  by_cases h : D ∪ E ⊆ w.H
  case neg =>
    obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp h
    obtain ⟨v,hv,hv',hy⟩ := ban hk hw x hx'
    exact ⟨v,hv,hv',Or.inl ⟨x,hx,hy⟩⟩
  obtain ⟨h1,h2⟩ := Set.union_subset_iff.mp h
  obtain ⟨A⟩ := make_family hD hE hd he
  let S : Set (Bits → R) := (fun x _ => x) '' w.H
  let F : Set (Bits → R → R) := insert (fun t => ⇑(A.F t))
    (insert (fun t => ⇑(A.F t).symm) ((fun g _ => g) '' w.F))
  let P := Reach A w.H
  have ps : ∀ i ∈ S, P i := by
    rintro _ ⟨a,ha,rfl⟩ c
    exact ⟨c,c.refl,c.const ha⟩
  have pf : ∀ g ∈ F, ∀ i, P i → P (fun t => g t (i t)) := by
    rintro _ (rfl|rfl|⟨g,hg,rfl⟩) i hi c <;> obtain ⟨d,hd',hi'⟩ := hi c
    · obtain ⟨e,he',_,hb⟩ := d.step w.zero hd h1 h2 i (fun t => A.F t (i t))
        (fun _ => rfl) (Or.inl hi')
      exact ⟨e,hd'.trans he',hb⟩
    · obtain ⟨e,he',ha,_⟩ := d.step w.zero hd h1 h2 (fun t => (A.F t).symm (i t)) i
        (fun _ => Homeomorph.apply_symm_apply _ _) (Or.inr hi')
      exact ⟨e,hd'.trans he',ha⟩
    · refine ⟨d,hd',fun t => ?_⟩
      obtain ⟨z,hz,hh,heq⟩ := hi' t
      exact ⟨_,w.nice _ hg hz,w.stab.2 _ hg _ hh,fun v hv => congrArg g (heq v hv)⟩
  have pb : ∀ i j, P i → P j → P (fun t => i t - j t) := by
    intro i j hi hj c
    obtain ⟨d,hd',hi'⟩ := hi c
    obtain ⟨e,he',hj'⟩ := hj d
    refine ⟨e,hd'.trans he',fun t => ?_⟩
    obtain ⟨z,hz,hh,heq⟩ := he'.2 hi' t
    obtain ⟨y,hy,hh',heq'⟩ := hj' t
    exact ⟨_,hz.sub hy,w.stab.1 _ hh _ hh',fun v hv => by rw [heq v hv,heq' v hv]⟩
  have hF : #F ≤ κ := ins_bd hk (ins_bd hk (mk_image_le.trans hw.2.2))
  obtain ⟨t,_,T,hT,ha,hs,hb⟩ := extend_ops hk (Set.univ : Set Bits) (by rwa [mk_univ,mk_bits])
    w.Y hw.2.1 S F (mk_image_le.trans hw.1) hF P ps pf pb
    (fun i hi y hy => Reach.fibers hi (fun hh => Set.disjoint_left.mp w.avoid hh hy))
  let G := (fun g => g t) '' F
  have hn : ∀ g ∈ G, Nice g := by
    rintro _ ⟨_,(rfl|rfl|⟨g,hg,rfl⟩),rfl⟩
    · exact (A.ser t).nice
    · exact (A.ser t).inv_nice
    · exact w.nice _ hg
  have ht : w.H ⊆ T := fun a hh => hs (fun _ => a) ⟨a,hh,rfl⟩
  have hg : w.F ⊆ G := fun g hg => ⟨fun _ => g,Or.inr (Or.inr ⟨g,hg,rfl⟩),rfl⟩
  exact ⟨⟨T,w.Y,G,ht w.zero,hb,hn,ha⟩,⟨ht,Set.Subset.rfl,hg⟩,
    ⟨hT,hw.2.1,mk_image_le.trans hF⟩,Or.inr ⟨A.F t,
      ⟨_,Or.inl rfl,rfl⟩,⟨_,Or.inr (Or.inl rfl),rfl⟩,A.im t⟩⟩

end World
end CDH
end

section
open Cardinal TopologicalSpace
open scoped Cardinal

namespace CDH
namespace World

def start : World where
  H := {0}
  Y := ∅
  F := ∅
  zero := rfl
  stab := by simp [Stable]
  nice := by simp
  avoid := by simp

variable {κ : Cardinal.{0}}

theorem upper {ι : Type} [LinearOrder ι] (g : ι → World)
    (hg : ∀ i j, i < j → (g i).Ext (g j))
    (hk : ℵ₀ ≤ κ) (hi : #ι ≤ κ) (hb : ∀ i, (g i).Bound κ) :
    ∃ w, w.Bound κ ∧ ∀ i, (g i).Ext w := by
  classical
  rcases isEmpty_or_nonempty ι with h|⟨i⟩
  · exact ⟨start,by simp [Bound,start,one_le_aleph0.trans hk],fun i => isEmptyElim i⟩
  let i := Classical.choice i
  let H := ⋃ i, (g i).H
  let Y := ⋃ i, (g i).Y
  let F := ⋃ i, (g i).F
  have hm (i j : ι) (hij : i ≤ j) : (g i).Ext (g j) :=
    hij.eq_or_lt.elim (fun h => h ▸ (g i).refl) (hg i j)
  have stab : Stable H F := by
    constructor
    · intro a ha b hb
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp ha
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hb
      exact Set.mem_iUnion.mpr ⟨max i j,(g _).stab.1 _ ((hm _ _ (le_max_left i j)).1 hi)
        _ ((hm _ _ (le_max_right i j)).1 hj)⟩
    · intro a ha b hb
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp ha
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hb
      exact Set.mem_iUnion.mpr ⟨max i j,(g _).stab.2 _ ((hm _ _ (le_max_left i j)).2.2 hi)
        _ ((hm _ _ (le_max_right i j)).1 hj)⟩
  have nice : ∀ f ∈ F, Nice f := by
    intro f hf
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hf
    exact (g i).nice _ hi
  have avoid : Disjoint H Y := by
    rw [Set.disjoint_left]
    intro a ha hb
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp ha
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hb
    exact Set.disjoint_left.mp (g (max i j)).avoid
      ((hm _ _ (le_max_left i j)).1 hi) ((hm _ _ (le_max_right i j)).2.1 hj)
  have bd {X : Type} (f : ι → Set X) (h : ∀ i, #(f i) ≤ κ) : #(⋃ i, f i) ≤ κ :=
    (mk_iUnion_le _).trans ((mul_le_mul' hi (ciSup_le' h)).trans_eq (mul_eq_self hk))
  exact ⟨⟨H,Y,F,Set.mem_iUnion.mpr ⟨i,(g i).zero⟩,stab,nice,avoid⟩,
    ⟨bd _ fun j => (hb j).1,bd _ fun j => (hb j).2.1,bd _ fun j => (hb j).2.2⟩,
    fun j => ⟨Set.subset_iUnion (fun i => (g i).H) j,Set.subset_iUnion (fun i => (g i).Y) j,
      Set.subset_iUnion (fun i => (g i).F) j⟩⟩

abbrev Idx := (𝔠 : Cardinal.{0}).ord.ToType
def budget (i : Idx) := max ℵ₀ #(Set.Iio i)

theorem Bound.mono {w : World} (hw : w.Bound κ) {μ : Cardinal.{0}} (h : κ ≤ μ) :
    w.Bound μ := ⟨hw.1.trans h,hw.2.1.trans h,hw.2.2.trans h⟩

theorem budget_lt (i : Idx) : budget i < 𝔠 := max_lt aleph0_lt_continuum (by simpa [Idx] using mk_Iio_lt i (by simp [Idx]))

theorem run (Q : Idx → World → Prop)
    (step : ∀ i (w : World), w.Bound (budget i) → ∃ v, w.Ext v ∧ v.Bound (budget i) ∧ Q i v) :
    ∃ w, ∀ i, ∃ v : World, v.Ext w ∧ Q i v := by
  classical
  let ok (i : Idx) (g : ∀ j, j < i → World) (v : World) :=
    v.Bound (budget i) ∧ Q i v ∧ ∀ j h, (g j h).Ext v
  let act (i : Idx) (g : ∀ j, j < i → World) :=
    if h : ∃ v, ok i g v then Classical.choose h else start
  let f : Idx → World := wellFounded_lt.fix act
  have h (i : Idx) : ok i (fun j _ => f j) (f i) := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have aux (j : Set.Iio i) : (f j).Bound (budget i) :=
        (ih _ j.2).1.mono (max_le_max le_rfl (mk_le_mk_of_subset (Set.Iio_subset_Iio
          (Set.mem_Iio.mp j.2).le)))
      obtain ⟨w,hw,hh⟩ := upper (fun j : Set.Iio i => f j)
        (fun j k hjk => (ih _ k.2).2.2 _ hjk)
        (le_max_left _ _) (le_max_right _ _) aux
      obtain ⟨v,hv,hb,hq⟩ := step i w hw
      have ex : ∃ v, ok i (fun j _ => f j) v :=
        ⟨v,hb,hq,fun j h => (hh ⟨j,h⟩).trans hv⟩
      change ok i _ (wellFounded_lt.fix act i)
      rw [WellFounded.fix_eq]
      change ok i _ (act i (fun j _ => f j))
      unfold act
      rw [dif_pos ex]
      exact Classical.choose_spec ex
  obtain ⟨w,_,hw⟩ := upper f (fun i j e => (h j).2.2 i e)
    aleph0_le_continuum (mk_ord_toType _).le (fun i => (h i).1.mono (budget_lt i).le)
  exact ⟨w,fun i => ⟨f i,hw i,(h i).2.1⟩⟩


abbrev Job := (ℕ → R) × (ℕ → R) × C(Bits,R)

theorem jobs : ∃ f : Idx → Job, Function.Surjective f := by
  have hr : #R ≤ 𝔠 := by
    have hi : Function.Injective (fun x : R => fun n => (red n x).val) :=
      fun x y h => red_all (fun k => ZMod.val_injective _ (congrFun h k))
    refine (mk_le_of_injective hi).trans ?_
    simp only [mk_arrow,lift_id,mk_nat]
    exact (power_le_power_right aleph0_le_continuum).trans_eq continuum_power_aleph0
  have hs : #(ℕ → R) ≤ 𝔠 := by
    simp only [mk_arrow,lift_id,mk_nat]
    exact (power_le_power_right hr).trans_eq continuum_power_aleph0
  have hc : #C(Bits,R) ≤ 𝔠 := by
    refine le_trans (mk_le_of_injective (f := fun f : C(Bits,R) => (⇑f) ∘ denseSeq Bits) ?_) hs
    intro f g h
    exact DFunLike.coe_injective ((denseRange_denseSeq Bits).equalizer f.continuous g.continuous h)
  have h : #Job ≤ #Idx := by
    simp only [Job,Idx,mk_ord_toType,mk_prod,lift_id]
    exact (mul_le_mul' hs ((mul_le_mul' hs hc).trans_eq continuum_mul_self)).trans_eq continuum_mul_self
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp h
  exact ⟨_,Function.invFun_surjective e.injective⟩

def JobDone (j : Job) (w : World) : Prop :=
  (DenseRange j.1 → DenseRange j.2.1 → w.Matched (Set.range j.1) (Set.range j.2.1)) ∧
  (Function.Injective j.2.2 → (∃ x ∈ Set.range j.2.2, x ∈ w.H) ∧
    (∃ x ∈ Set.range j.2.2, x ∈ w.Y))

theorem Matched.mono {w v : World} {D E : Set R} (h : w.Matched D E) (hv : w.Ext v) :
    v.Matched D E := by
  rcases h with ⟨x,hx,hy⟩|⟨f,hf,hg,he⟩
  · exact Or.inl ⟨x,hx,hv.2.1 hy⟩
  · exact Or.inr ⟨f,hv.2.2 hf,hv.2.2 hg,he⟩

theorem do_job {w : World} (hk : ℵ₀ ≤ κ) (hc : κ < 𝔠) (hw : w.Bound κ) (j : Job) :
    ∃ v, w.Ext v ∧ v.Bound κ ∧ JobDone j v := by
  have first : ∃ v, w.Ext v ∧ v.Bound κ ∧ (DenseRange j.1 → DenseRange j.2.1 →
      v.Matched (Set.range j.1) (Set.range j.2.1)) := by
    by_cases h : DenseRange j.1 ∧ DenseRange j.2.1
    · obtain ⟨v,hv,hv',hm⟩ := matching hk hc hw h.1 h.2
        (Set.countable_range _) (Set.countable_range _)
      exact ⟨v,hv,hv',fun _ _ => hm⟩
    exact ⟨w,w.refl,hw,fun a b => (h ⟨a,b⟩).elim⟩
  obtain ⟨v,hv,hv',hm⟩ := first
  by_cases h : Function.Injective j.2.2
  case neg => exact ⟨v,hv,hv',hm,fun he => (h he).elim⟩
  have hu : κ < #(Set.range j.2.2) := by
    rw [← mk_congr (Equiv.ofInjective _ h),mk_bits]
    exact hc
  obtain ⟨u,huv,hu',x,hx,hx'⟩ := enlarge hk hv' _ hu
  obtain ⟨y,hy,hy'⟩ := Set.not_subset.mp (show ¬ Set.range j.2.2 ⊆ u.H from
    fun e => hu.not_ge ((mk_le_mk_of_subset e).trans hu'.1))
  obtain ⟨z,hz,hz',hyz⟩ := ban hk hu' y hy'
  exact ⟨z,(hv.trans huv).trans hz,hz',fun a b => (hm a b).mono (huv.trans hz),
    fun _ => ⟨⟨x,hx,hz.1 hx'⟩,⟨y,hy,hyz⟩⟩⟩

theorem global : ∃ w, ∀ j, JobDone j w := by
  obtain ⟨f,hf⟩ := jobs
  obtain ⟨w,hw⟩ := run (fun i => JobDone (f i)) (fun i _ h =>
    do_job (le_max_left _ _) (budget_lt i) h (f i))
  refine ⟨w,fun j => ?_⟩
  obtain ⟨i,rfl⟩ := hf j
  obtain ⟨v,hv,hm,hh⟩ := hw i
  refine ⟨fun a b => (hm a b).mono hv,fun hi => ?_⟩
  obtain ⟨⟨x,hx,hx'⟩,⟨y,hy,hy'⟩⟩ := hh hi
  exact ⟨⟨x,hx,hv.1 hx'⟩,⟨y,hy,hv.2.1 hy'⟩⟩
end World
end CDH
end

section
open Topology Filter Set TopologicalSpace
open scoped ENNReal

namespace CDH

theorem nearby (U : Set R) (hu : IsOpen U) {x : R} (hx : x ∈ U) :
    ∃ y ∈ U, y ≠ x := by
  obtain ⟨ε,hε,h⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds hx)
  obtain ⟨k,hk⟩ := small_two hε
  refine ⟨x + 2^k,h ?_,?_⟩
  · rwa [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left]
  · simpa only [ne_eq,add_eq_left] using (pow_ne_zero k (two_ne_zero : (2:R) ≠ 0))

abbrev Patch := {s : Set R // IsOpen s ∧ s.Nonempty}

theorem narrow {ε : ℝ≥0∞} (he : 0 < ε) {U : Set R} (hu : IsOpen U) {x : R} (hx : x ∈ U) :
    ∃ V : Patch, closure V.val ⊆ U ∧ Metric.ediam V.val ≤ ε := by
  have hp := Metric.eball_mem_nhds x (ENNReal.div_pos he.ne' (by norm_num : (2:ℝ≥0∞) ≠ ∞))
  obtain ⟨s,hs,hc,hsub⟩ := exists_mem_nhds_isClosed_subset (inter_mem (hu.mem_nhds hx) hp)
  have hi := interior_subset (s := s)
  refine ⟨⟨interior s,isOpen_interior,x,mem_interior_iff_mem_nhds.mpr hs⟩,
    ((closure_minimal hi hc).trans hsub).trans inter_subset_left,?_⟩
  exact (Metric.ediam_mono ((hi.trans hsub).trans inter_subset_right)).trans
    (Metric.ediam_eball_le.trans_eq (ENNReal.mul_div_cancel (by norm_num) (by norm_num)))

theorem subpatch {ε : ℝ≥0∞} (he : 0 < ε) (U : Patch) {V : Set R}
    (ho : IsOpen V) (hd : Dense V) : ∃ f : Bool → Patch,
      (∀ b, closure (f b).val ⊆ U.val ∩ V ∧ Metric.ediam (f b).val ≤ ε) ∧
      Disjoint (f false).val (f true).val := by
  have hu := U.property.1.inter ho
  obtain ⟨x,hx⟩ := hd.inter_open_nonempty _ U.property.1 U.property.2
  obtain ⟨y,hy,hne⟩ := nearby _ hu hx
  obtain ⟨a,b,ha,hb,hya,hxb,hab⟩ := t2_separation hne
  obtain ⟨A,hA,hA'⟩ := narrow he (hu.inter ha) ⟨hy,hya⟩
  obtain ⟨B,hB,hB'⟩ := narrow he (hu.inter hb) ⟨hx,hxb⟩
  refine ⟨fun i => if i then B else A,?_,disjoint_of_subset
    ((subset_closure.trans hA).trans inter_subset_right)
    ((subset_closure.trans hB).trans inter_subset_right) hab⟩
  rintro (_|_)
  · exact ⟨hA.trans inter_subset_left,hA'⟩
  · exact ⟨hB.trans inter_subset_left,hB'⟩

open CantorScheme in
theorem residual_copy {V : ℕ → Set R} (ho : ∀ n, IsOpen (V n)) (hd : ∀ n, Dense (V n))
    (U : Set R) (hu : IsOpen U) (hne : U.Nonempty) :
    ∃ f : C(Bits,R), Function.Injective f ∧ range f ⊆ U ∩ ⋂ n, V n := by
  obtain ⟨ε,_,he,ht⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one' ℝ≥0∞)
  choose T hT using fun n W => subpatch (he (n+1)).1 W (ho n) (hd n)
  let p : List Bool → Patch := List.rec ⟨U,hu,hne⟩ fun b l W => T l.length W b
  let A (l : List Bool) := (p l).val
  have hstep (l : List Bool) (b : Bool) : closure (A (b::l)) ⊆ A l ∩ V l.length ∧
      Metric.ediam (A (b::l)) ≤ ε (l.length+1) := (hT _ (p l)).1 b
  have ha : ClosureAntitone A := fun l b => (hstep l b).1.trans inter_subset_left
  have hv : VanishingDiam A := by
    intro x
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [PiNat.res_succ]
    simpa only [PiNat.res_length] using (hstep (PiNat.res x m) (x m)).2
  have hj : CantorScheme.Disjoint A := by
    rintro l (_|_) (_|_) h <;> try contradiction
    · exact (hT _ (p l)).2
    · exact (hT _ (p l)).2.symm
  have dom (x : Bits) : x ∈ (inducedMap A).1 := by
    rw [ha.map_of_vanishingDiam hv (fun l => (p l).property.2)]
    exact mem_univ _
  let g : Bits → (inducedMap A).1 := fun x => ⟨x,dom x⟩
  refine ⟨⟨_,hv.map_continuous.comp (show Continuous g by unfold g; fun_prop)⟩,
    hj.map_injective.comp (fun _ _ h => congrArg Subtype.val h),?_⟩
  rintro _ ⟨x,rfl⟩
  refine ⟨map_mem (g x) 0,mem_iInter.mpr fun n => ?_⟩
  have h := map_mem (g x) (n+1)
  rw [PiNat.res_succ] at h
  have h' := ((hstep _ _).1 (subset_closure h)).2
  rwa [PiNat.res_length] at h'


namespace World
variable {w : World} (hw : ∀ j, JobDone j w)
include hw

theorem hits {V : ℕ → Set R} (ho : ∀ n, IsOpen (V n)) (hd : ∀ n, Dense (V n))
    (U : Set R) (hu : IsOpen U) (hne : U.Nonempty) :
    ∃ x ∈ w.H, x ∈ U ∩ ⋂ n, V n := by
  obtain ⟨f,hi,hf⟩ := residual_copy ho hd U hu hne
  obtain ⟨x,hx,hx'⟩ := ((hw (0,0,f)).2 hi).1
  exact ⟨x,hx',hf hx⟩

theorem dense : Dense w.H := by
  rw [dense_iff_inter_open]
  intro U hu hne
  obtain ⟨x,hx,hx',_⟩ := hits hw (V := fun _ => univ) (fun _ => isOpen_univ)
    (fun _ => dense_univ) U hu hne
  exact ⟨x,hx',hx⟩

theorem baire : BaireSpace w.H := by
  constructor
  intro f ho hd
  choose V hv he using fun n => isOpen_induced_iff.mp (ho n)
  have hr : DenseRange (Subtype.val : w.H → R) := denseRange_subtype_val.mpr (dense hw)
  have hd' (n) : Dense (V n) := by
    refine (hr.dense_image continuous_subtype_val (hd n)).mono ?_
    rw [← he]
    exact image_preimage_subset _ _
  rw [dense_iff_inter_open]
  intro U hu hne
  obtain ⟨W,hW,rfl⟩ := isOpen_induced_iff.mp hu
  obtain ⟨x,hx⟩ := hne
  obtain ⟨a,ha,ha',hV⟩ := hits hw hv hd' W hW ⟨x.val,hx⟩
  refine ⟨⟨a,ha⟩,ha',mem_iInter.mpr fun n => ?_⟩
  rw [← he]
  exact mem_iInter.mp hV n

theorem crowded (x : w.H) : ¬ IsOpen ({x} : Set w.H) := by
  intro h
  obtain ⟨U,hu,he⟩ := isOpen_induced_iff.mp h
  have hx : x.val ∈ U := show x ∈ (Subtype.val ⁻¹' U : Set w.H) by rw [he]; rfl
  obtain ⟨y,hy,hne⟩ := nearby _ hu hx
  obtain ⟨z,hz,hz',hne'⟩ := (dense hw).exists_mem_open (hu.sdiff isClosed_singleton)
    ⟨y,hy,show y ∉ ({x.val} : Set R) from hne⟩
  have hz'' : (⟨z,hz⟩ : w.H) ∈ (Subtype.val ⁻¹' U : Set w.H) := hz'
  rw [he,mem_singleton_iff] at hz''
  exact hne' (congrArg Subtype.val hz'')

theorem no_copy (f : Bits → w.H) (hf : IsEmbedding f) : False := by
  let g : C(Bits,R) := ⟨fun t => (f t).val,continuous_subtype_val.comp hf.continuous⟩
  obtain ⟨x,⟨t,rfl⟩,hx⟩ := ((hw (0,0,g)).2 (Subtype.val_injective.comp hf.injective)).2
  exact Set.disjoint_left.mp w.avoid (f t).property hx

theorem cdh (D E : Set w.H) (hd : D.Countable) (he : E.Countable) (hD : Dense D)
    (hE : Dense E) : ∃ h : w.H ≃ₜ w.H, h '' D = E := by
  have hr : DenseRange (Subtype.val : w.H → R) := denseRange_subtype_val.mpr (dense hw)
  let : Nonempty w.H := ⟨⟨0,w.zero⟩⟩
  obtain ⟨d,hde⟩ := (hd.image Subtype.val).exists_eq_range (hD.nonempty.image _)
  obtain ⟨e,hee⟩ := (he.image Subtype.val).exists_eq_range (hE.nonempty.image _)
  have hdr : DenseRange d := show Dense (range d) by
    rw [← hde]; exact hr.dense_image continuous_subtype_val hD
  have her : DenseRange e := show Dense (range e) by
    rw [← hee]; exact hr.dense_image continuous_subtype_val hE
  have hh : w.Matched (Subtype.val '' D) (Subtype.val '' E) := by
    rw [hde,hee]
    exact (hw (d,e,0)).1 hdr her
  rcases hh with ⟨x,hx,hy⟩|⟨h,hf,hg,him⟩
  · have hs : x ∈ w.H := by
      rcases hx with ⟨x,_,rfl⟩|⟨x,_,rfl⟩ <;> exact x.property
    exact (Set.disjoint_left.mp w.avoid hs hy).elim
  have ht (x : R) : x ∈ w.H ↔ h x ∈ w.H := by
    refine ⟨w.stab.2 _ hf _, fun hx => ?_⟩
    simpa using w.stab.2 _ hg _ hx
  refine ⟨h.subtype ht,Set.image_injective.mpr (Subtype.val_injective (p := (· ∈ w.H))) ?_⟩
  rw [image_image,← him,image_image]
  rfl
end World
end CDH
end

open TopologicalSpace

theorem CDH.refute.{u} : ¬ (type_of% @OMA.S_arxiv_2501_09455.main.{u}) := by
  intro claim
  obtain ⟨w,hw⟩ := CDH.World.global
  let G : AddSubgroup CDH.R :=
    { carrier := w.H
      zero_mem' := w.zero
      neg_mem' := fun {x} hx => by simpa using w.stab.1 _ w.zero x hx
      add_mem' := fun {x y} hx hy => by
        have h := w.stab.1 _ hx _ (w.stab.1 _ w.zero _ hy)
        simpa using h }
  let : BaireSpace w.H := CDH.World.baire hw
  let e : ULift.{u} (Multiplicative G) ≃ₜ w.H := Homeomorph.ulift
  let : BaireSpace (ULift.{u} (Multiplicative G)) := e.symm.baireSpace
  let : MetrizableSpace (ULift.{u} (Multiplicative G)) := e.isEmbedding.metrizableSpace
  let : SeparableSpace (ULift.{u} (Multiplicative G)) :=
    e.symm.surjective.denseRange.separableSpace e.symm.continuous
  have hc : ∀ x : ULift.{u} (Multiplicative G), ¬ IsOpen ({x} : Set _) := by
    intro x h
    have := e.isOpen_image.mpr h
    rw [Set.image_singleton] at this
    exact CDH.World.crowded hw (e x) this
  refine (claim _ hc ?_).elim (fun f hf => CDH.World.no_copy hw _ (e.isEmbedding.comp hf))
  intro D E hd he hD hE
  obtain ⟨h,hh⟩ := CDH.World.cdh hw (e '' D) (e '' E) (hd.image _) (he.image _)
    (e.surjective.denseRange.dense_image e.continuous hD)
    (e.surjective.denseRange.dense_image e.continuous hE)
  refine ⟨(e.trans h).trans e.symm,Set.image_injective.mpr e.injective ?_⟩
  rw [← hh,Set.image_image,Set.image_image]
  simp only [Homeomorph.trans_apply,Homeomorph.apply_symm_apply]

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2501_09455.main) := by
  exact CDH.refute
