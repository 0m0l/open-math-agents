import OMAReductions.R_opg_linial_berge_path_partition_duality_R1_H2_R2

-- Credit: @longvvy

/-!
The two-colour case of the Linial–Berge inequality.
Inspired by E. Berger and I. Ben-Arroyo Hartman, European J. Combin. 29
(2008), 179–192, doi:10.1016/j.ejc.2006.10.003.
We use minimum cost permutations and integer potentials to handle
the alternating-path exchanges.
-/

namespace OMA.LinialTwo
open Finset OMA.S_opg_linial_berge_path_partition_duality
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]

/-- Costs on rows, with columns indexed by the row that owns them. -/
def Run (a : V → V → ℤ) (f : ℕ → V) (z : ℕ → ℤ) (n : ℕ) :=
  ∀ k < n, z (k+1) + a (f k) (f (k+1)) ≤ z k + a (f (k+1)) (f (k+1))

omit [Fintype V] [DecidableEq V] in
theorem Run.add {a : V → V → ℤ} {f z n} (h : Run a f z n) (y : V) :
    ∃ f' z', Run a f' z' (n+1) ∧ f' 0 = f 0 ∧ z' 0 = z 0 ∧ f' (n+1) = y ∧
      z' (n+1) = z n + a y y - a (f n) y := by
  refine ⟨fun i => if i ≤ n then f i else y,
    fun i => if i ≤ n then z i else z n + a y y - a (f n) y, ?_, by simp, by simp,
    by simp, by simp⟩
  intro k hk
  by_cases e : k = n
  · subst k
    simp only [if_pos le_rfl, if_neg (Nat.not_succ_le_self _)]
    omega
  · simp only [if_pos (show k ≤ n by omega),if_pos (show k+1 ≤ n by omega)]
    exact h k (by omega)

theorem cycle_bound (a : V → V → ℤ) (opt : ∀ q : Equiv.Perm V,
    ∑ i, a i i ≤ ∑ i, a i (q i)) (n : ℕ) (f : ℕ → V) (z : ℕ → ℤ)
    (h : Run a f z n) (hc : f n = f 0) : z n ≤ z 0 := by
  induction n using Nat.strong_induction_on generalizing f z with
  | h n ih =>
    by_cases hn : n = 0
    · subst n; exact le_rfl
    by_cases hr : ∃ i j, i < j ∧ j < n ∧ f i = f j
    · obtain ⟨i,j,hij,hjn,he⟩ := hr
      have mid := ih (j-i) (by omega) (fun k => f (i+k)) (fun k => z (i+k))
        (fun k hk => by simpa [Nat.add_assoc] using h (i+k) (by omega))
        (by simpa [Nat.add_sub_of_le hij.le] using he.symm)
      simp only [Nat.add_sub_of_le hij.le, Nat.add_zero] at mid
      let g := fun k => if k ≤ i then f k else f (k+(j-i))
      let u := fun k => if k ≤ i then z k else z (k+(j-i))
      have hs : Run a g u (n-(j-i)) := by
        intro k hk
        rcases lt_trichotomy k i with hki|rfl|hki
        · simp only [g,u,if_pos hki.le,if_pos (show k+1 ≤ i by omega)]
          exact h k (by omega)
        · simp only [g,u,if_pos le_rfl,if_neg (Nat.not_succ_le_self _),
            show k+1+(j-k) = j+1 by omega,he]
          have := h j hjn
          omega
        · simpa [g,u,hki.not_ge,show ¬ k+1 ≤ i by omega,
            show k+1+(j-i) = k+(j-i)+1 by omega] using h (k+(j-i)) (by omega)
      have ht : i < n-(j-i) := by omega
      have hx := ih _ (by omega : n-(j-i) < n) g u hs
        (by simp [g,ht.not_ge,Nat.sub_add_cancel (show j-i ≤ n by omega),hc])
      simpa [u,ht.not_ge,Nat.sub_add_cancel (show j-i ≤ n by omega)] using hx
    let g : Fin n → V := fun i => f i
    have inj : Function.Injective g := by
      intro i j e
      rcases lt_trichotomy i.val j.val with l|l|l
      · exact (hr ⟨_,_,l,j.isLt,e⟩).elim
      · exact Fin.ext l
      · exact (hr ⟨_,_,l,i.isLt,e.symm⟩).elim
    let q := (finRotate n).extendDomain (Equiv.ofInjective g inj)
    have hq (k : Fin n) : q (g k) = f (k.val+1) := by
      have r : q (g k) = g (finRotate n k) :=
        Equiv.Perm.extendDomain_apply_image _ (Equiv.ofInjective g inj) k
      rw [r]
      cases n with
      | zero => exact Fin.elim0 k
      | succ m =>
        by_cases e : k = Fin.last m
        · subst k
          rw [finRotate_last]
          exact hc.symm
        · exact congrArg f (coe_finRotate_of_ne_last e)
    have ht : 0 ≤ ∑ i, (a (g i) (q (g i)) - a (g i) (g i)) := by
      let d : V → ℤ := fun i => a i (q i) - a i i
      change 0 ≤ ∑ i, d (g i)
      rw [← sum_image (f := d) (s := univ) inj.injOn]
      rw [sum_subset (subset_univ _) (f := d) (by
        intro x _ hx
        have hnr : x ∉ Set.range g := by simpa using hx
        simp only [d,q,Equiv.Perm.extendDomain_apply_not_subtype _ _ hnr, sub_self])]
      simpa only [d,sum_sub_distrib,sub_nonneg] using opt q
    have hw := sum_le_sum (s := univ) (fun i (_ : i ∈ (univ : Finset (Fin n))) =>
      show z (i.val+1) - z i.val ≤
        a (g (finRotate n i)) (g (finRotate n i)) - a (g i) (q (g i)) from by
        have eq : g (finRotate n i) = f (i.val+1) :=
          (Equiv.Perm.extendDomain_apply_image (finRotate n) (Equiv.ofInjective g inj) i).symm.trans (hq i)
        rw [eq,hq]
        dsimp [g]
        have := h i i.isLt
        omega)
    rw [Fin.sum_univ_eq_sum_range (fun i => z (i+1) - z i), sum_range_sub,
      sum_sub_distrib, Equiv.sum_comp (finRotate n) (fun i => a (g i) (g i))] at hw
    rw [sum_sub_distrib] at ht
    omega

end OMA.LinialTwo

namespace OMA.LinialTwo
open Finset OMA.S_opg_linial_berge_path_partition_duality
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]

/-- Least row potentials for an optimal assignment. -/
theorem potentials (a : V → V → ℤ) (ha : ∀ i j, a i j ≤ 2)
    (opt : ∀ q : Equiv.Perm V, ∑ i, a i i ≤ ∑ i, a i (q i)) :
    ∃ x : V → ℤ, (∀ i, a i i ≤ x i ∧ x i ≤ 2) ∧
      (∀ i j, x i + a j j ≤ x j + a i j) ∧
      ∀ y : V → ℤ, (∀ i, a i i ≤ y i) →
        (∀ i j, y i + a j j ≤ y j + a i j) → ∀ i, x i ≤ y i := by
  let R (i : V) (d : ℤ) := ∃ n f z, Run a f z n ∧ z 0 = a (f 0) (f 0) ∧ f n = i ∧ z n = d
  have hb (i : V) : R i (a i i) := ⟨0,fun _ => i, fun _ => a i i,
    fun _ hk => (Nat.not_lt_zero _ hk).elim,rfl,rfl,rfl⟩
  have bd (i : V) (d : ℤ) (hd : R i d) : d ≤ 2 := by
    obtain ⟨n,f,z,h,he,_,rfl⟩ := hd
    obtain ⟨g,u,t,e,b,c,l⟩ := h.add (f 0)
    have := cycle_bound a opt _ _ _ t (c.trans e.symm)
    have := ha (f n) (f 0)
    omega
  choose x hx hm using fun i => Int.exists_greatest_of_bdd (P := R i) ⟨2,bd i⟩ ⟨_,hb i⟩
  refine ⟨x,fun i => ⟨hm i _ (hb i),bd i _ (hx i)⟩,?_,?_⟩
  · intro i j
    obtain ⟨n,f,z,h,he,ef,ez⟩ := hx i
    obtain ⟨g,u,t,e,b,c,l⟩ := h.add j
    have := hm j _ ⟨_,_,_,t,by rw [b,e,he],c,rfl⟩
    rw [ez,ef] at l
    omega
  · intro y hy hy' i
    obtain ⟨n,f,z,h,he,ef,ez⟩ := hx i
    suffices ∀ k ≤ n, z k ≤ y (f k) by simpa [ef,ez] using this n le_rfl
    intro k
    induction k with
    | zero => exact fun _ => he.le.trans (hy _)
    | succ k ih =>
      intro hk
      have := ih (by omega)
      have := h k hk
      have := hy' (f k) (f (k+1))
      omega

end OMA.LinialTwo

namespace OMA.LinialTwo
open Finset OMA.S_opg_linial_berge_path_partition_duality
open scoped Classical
variable {V : Type} [Fintype V]

/-- A zero-cost row is an arc on a path, a fixed point is charged one,
and any other unused outgoing slot is charged two. -/
structure Plan (D : Digraph V) where
  p : Equiv.Perm V
  c : V → ℤ
  ok : ∀ i, (0 ≤ c i ∧ c i ≤ 2) ∧ (c i = 0 → D.Adj i (p i)) ∧ (c i = 1 ↔ p i = i)
  rank : V → ℕ
  inc : ∀ i, c i = 0 → rank i < rank (p i)

variable {D : Digraph V}
namespace Plan
variable (P : Plan D)
def score := ∑ i, P.c i
def Best := ∀ Q : Plan D, P.score ≤ Q.score

theorem exists_best (D : Digraph V) : ∃ P : Plan D, P.Best := by
  have h : ∃ n : ℕ, ∃ Q : Plan D, Q.score = n := by
    let Q : Plan D := ⟨Equiv.refl _,fun _ => 1,by simp,fun _ => 0,by simp⟩
    exact ⟨Q.score.toNat,Q,(Int.toNat_of_nonneg (sum_nonneg fun i _ => (Q.ok i).1.1)).symm⟩
  obtain ⟨Q,hq⟩ := Nat.find_spec h
  refine ⟨Q,fun R => ?_⟩
  have hr : R.score = R.score.toNat :=
    (Int.toNat_of_nonneg (sum_nonneg fun i _ => (R.ok i).1.1)).symm
  rw [hq,hr]
  exact_mod_cast Nat.find_min' h ⟨R,hr⟩

structure Net (A : V → V → Prop) : Prop where
  diag : ∀ i, A i i → P.c i = 0
  edge : ∀ i j, A i j → D.Adj i (P.p j)
  dag : ∃ r : V → ℕ, (∀ i, P.c i = 0 → r i < r (P.p i)) ∧
    ∀ i j, A i j → r i < r (P.p j)

structure Feas (A : V → V → Prop) (x : V → ℤ) : Prop where
  lim : ∀ i, P.c i ≤ x i ∧ x i ≤ 2
  step : ∀ i, x (P.p i) + P.c i ≤ x i + 1
  arc : ∀ i j, A i j → x i + P.c j ≤ x j

def Least (A : V → V → Prop) (x : V → ℤ) :=
  P.Feas A x ∧ ∀ y, P.Feas A y → ∀ i, x i ≤ y i

theorem least_net (opt : P.Best) {A} (hA : P.Net A) : ∃ x, P.Least A x := by
  obtain ⟨r,hr,hr'⟩ := hA.dag
  let a (i j : V) : ℤ := if i = j then P.c i else if i = P.p j then 1 else if A i j then 0 else 2
  have diag (i) : a i i = P.c i := by simp [a]
  have spec (i j) : (0 ≤ a i j ∧ a i j ≤ 2) ∧
      (a i j = 0 → D.Adj i (P.p j) ∧ r i < r (P.p j)) ∧ (a i j = 1 ↔ P.p j = i) := by
    by_cases e : i = j
    · subst j
      rw [diag]
      exact ⟨(P.ok i).1,fun h => ⟨(P.ok i).2.1 h,hr i h⟩,(P.ok i).2.2⟩
    by_cases f : i = P.p j
    · simp only [a,if_neg e,if_pos f]; exact ⟨by omega, by omega, fun _ => f.symm,fun _ => trivial⟩
    by_cases g : A i j
    · simp [a,e,f,g,Ne.symm f,hA.edge i j g,hr' i j g]
    · simp [a,e,f,g,Ne.symm f]
  have mincost (q : Equiv.Perm V) : ∑ i, a i i ≤ ∑ i, a i (q i) := by
    let Q : Plan D := ⟨q.trans P.p,fun i => a i (q i),
      fun i => ⟨(spec i _).1,fun h => ((spec i _).2.1 h).1,(spec i _).2.2⟩,r,
      fun i h => ((spec i _).2.1 h).2⟩
    simp only [diag]
    exact opt Q
  obtain ⟨x,b,d,m⟩ := potentials a (fun i j => (spec i j).1.2) mincost
  simp only [diag] at b d m
  refine ⟨x,⟨b,fun i => ?_,fun i j e => ?_⟩,?_⟩
  · have h := d (P.p i) i
    rw [(spec _ _).2.2.mpr rfl] at h
    exact h
  · have h := d i j
    have ne : i ≠ P.p j := fun h => (ne_of_lt (hr' i j e)) (congrArg r h)
    by_cases f : i = j
    · subst j
      rw [hA.diag i e,add_zero]
    simp [a,f,ne,e] at h
    exact h
  · intro y hy
    apply m y (fun i => (hy.lim i).1)
    intro i j
    by_cases e : i = j
    · subst j; rw [diag]
    by_cases f : i = P.p j
    · rw [(spec _ _).2.2.mpr f.symm,f]
      exact hy.step j
    by_cases g : A i j
    · simpa [a,e,f,g] using hy.arc i j g
    have := hy.lim j
    have := hy.lim i
    simp only [a,if_neg e,if_neg f,if_neg g]
    omega

end Plan

end OMA.LinialTwo

namespace OMA.LinialTwo.Plan
open Finset OMA.S_opg_linial_berge_path_partition_duality
open scoped Classical
variable {V : Type} {D : Digraph V} (P : Plan D)

/-- Running maximum of the row label along the selected path. -/
noncomputable def peak (x : V → ℤ) (i : V) : ℤ :=
  if _h : P.c (P.p.symm i) = 0 then max (x i) (peak x (P.p.symm i)) else x i
termination_by P.rank i
decreasing_by simpa using P.inc (P.p.symm i) _h

theorem peak_next (x : V → ℤ) (i : V) :
    P.peak x (P.p i) = if P.c i = 0 then max (x (P.p i)) (P.peak x i) else x (P.p i) := by
  rw [peak]
  simp

theorem below (x : V → ℤ) (i : V) : x i ≤ P.peak x i := by
  rw [peak]
  split <;> simp

theorem peak_bound {x b : V → ℤ} (h : ∀ i, x i ≤ b i)
    (s : ∀ i, P.c i = 0 → b i ≤ b (P.p i)) (i : V) : P.peak x i ≤ b i := by
  induction i using (measure P.rank).wf.induction with
  | h i ih =>
    rw [peak]
    split
    next e =>
      have lt : P.rank (P.p.symm i) < P.rank i := by simpa using P.inc _ e
      exact max_le (h _) ((ih _ lt).trans (by simpa using s _ e))
    next => exact h _

variable {A : V → V → Prop} {x : V → ℤ}
theorem peaks (hx : P.Feas A x) (i : V) :
    (P.c i ≤ P.peak x i ∧ P.peak x i ≤ 2) ∧
    (P.c i ≠ 0 → P.peak x i = x i) ∧
    P.peak x (P.p i) = max (x (P.p i)) (P.peak x i - P.c i) ∧
    P.peak x (P.p i) ≤ P.peak x i - P.c i + 1 := by
  have up (j) : P.peak x j ≤ 2 :=
    P.peak_bound (b := fun _ => 2) (fun t => (hx.lim t).2) (fun _ _ => le_rfl) j
  have h := P.below x i
  have := hx.lim i
  have := (P.ok i).1
  have := hx.step i
  have := (P.ok (P.p i)).1
  have := hx.lim (P.p i)
  have := up i
  have eq := P.peak_next x i
  by_cases e : P.c i = 0
  · rw [if_pos e] at eq; omega
  rw [if_neg e] at eq
  by_cases f : P.c i = 1
  · rw [(P.ok i).2.2.mp f] at eq ⊢
    omega
  omega

def marked (x : V → ℤ) (i : V) :=
  P.peak x i = P.peak x (P.p.symm i) - P.c (P.p.symm i) + 1

theorem mark_eq (hx : P.Feas A x) {i} (h : P.marked x i) :
    x i = P.peak x i ∧ 1 ≤ x i ∧ x (P.p.symm i) = P.peak x (P.p.symm i) := by
  have b := P.peaks hx (P.p.symm i)
  have a := hx.step (P.p.symm i)
  rw [P.p.apply_symm_apply] at a b
  have := P.below x (P.p.symm i)
  unfold marked at h
  omega

structure State (A : V → V → Prop) (x : V → ℤ) : Prop where
  net : P.Net A
  low : P.Least A x
  tight : ∀ i j, A i j → 1 ≤ x i ∧ x i = P.peak x i ∧ x i + P.c j = x j

end OMA.LinialTwo.Plan

namespace OMA.LinialTwo.Plan
open Finset OMA.S_opg_linial_berge_path_partition_duality
open scoped Classical
variable {V : Type} [Fintype V] {D : Digraph V} (P : Plan D)

variable {A : V → V → Prop} {x : V → ℤ}

def extra (A : V → V → Prop) (u j i k : V) : Prop :=
  A i k ∨ (i = u ∧ k = j)

theorem enlarge (s : P.State A x) {u j : V} (e : D.Adj u (P.p j))
    (ne : u ≠ P.p j) (hu : P.marked x u) (hv : P.marked x (P.p j))
    (eq : x u = x (P.p j)) : P.Net (extra A u j) := by
  have h := s.low.1
  obtain ⟨a,b,_⟩ := P.mark_eq h hu
  obtain ⟨d,_,t⟩ := P.mark_eq h hv
  rw [P.p.symm_apply_apply] at t
  unfold marked at hv
  rw [P.p.symm_apply_apply] at hv
  have uj : u ≠ j := by
    rintro rfl
    have := (P.peaks h u).2.2
    have := (P.ok u).1
    have : P.c u ≠ 1 := fun g => ne ((P.ok u).2.2.mp g).symm
    have := h.lim u
    omega
  obtain ⟨r,hr,ht⟩ := s.net.dag
  let l (i : V) := (P.peak x (P.p.symm i) - P.c (P.p.symm i)).toNat
  have lp i : l (P.p i) = (P.peak x i - P.c i).toNat := by simp [l]
  have bound i : l i ≤ (P.peak x i).toNat := by
    have hl := (P.peaks h (P.p.symm i)).2.2.1
    rw [P.p.apply_symm_apply] at hl
    unfold l
    omega
  let M := (∑ i, r i) + 1
  have rb i : r i < M := Nat.lt_succ_of_le (single_le_sum (f := r) (fun _ _ => Nat.zero_le _)
    (mem_univ i))
  let w i := l i * (M+1) + if i = P.p j then M else r i
  have inc (i v : V) (hi : r i < r v) (hl : (P.peak x i).toNat ≤ l v) : w i < w v := by
    have := rb i
    have hle := bound i
    dsimp only [w]
    by_cases k : l i < l v
    · have hw := Nat.mul_le_mul_right (M+1) k
      rw [Nat.succ_mul] at hw
      split_ifs <;> omega
    have he : l i = l v := by omega
    have hne : i ≠ P.p j := by
      intro hii
      subst i
      rw [lp] at he
      have := (P.peaks h j).1
      omega
    rw [he,if_neg hne]
    split <;> omega
  refine ⟨?_,?_,w,?_,?_⟩
  · rintro i (g|⟨rfl,rfl⟩)
    · exact s.net.diag i g
    · exact (uj rfl).elim
  · rintro i k (g|⟨rfl,rfl⟩)
    · exact s.net.edge i k g
    · exact e
  · intro i hi
    apply inc i _ (hr i hi)
    rw [lp,hi,sub_zero]
  · rintro i k (g|⟨rfl,rfl⟩)
    · apply inc i _ (ht i k g)
      obtain ⟨_,hi,he⟩ := s.tight i k g
      rw [lp]
      have := P.below x k
      omega
    · have he : l i = l (P.p k) := by
        unfold marked at hu
        rw [lp]
        unfold l
        omega
      simp only [w,he,if_neg ne,ite_true]
      exact Nat.add_lt_add_left (rb _) _

variable {A : V → V → Prop} {x z : V → ℤ}

/-- Retain exactly the old constraints whose head potential is unchanged. -/
def kept (A : V → V → Prop) (x z : V → ℤ) (i j : V) : Prop := A i j ∧ z j = x j

omit [Fintype V] in
theorem preserve (s : P.State A x) (hz : P.Feas A z) {y : V → ℤ} (hy : P.Feas (kept A x z) y)
    (i : V) (e : z i = x i) : x i ≤ y i := by
  let l k := if z k = x k then min (x k) (y k) else x k
  have hx := s.low.1
  have hl : P.Feas A l := by
    constructor
    · intro k
      have := hx.lim k
      have := hy.lim k
      unfold l
      split <;> omega
    · intro k
      have := hx.step k
      have := hy.step k
      have := s.low.2 z hz (P.p k)
      have := hz.lim (P.p k)
      have := hy.lim k
      unfold l
      split_ifs <;> omega
    · intro k j a
      obtain ⟨_,_,he⟩ := s.tight k j a
      by_cases h : z j = x j
      · have := hy.arc k j ⟨a,h⟩
        have := hz.arc k j a
        have := s.low.2 z hz k
        have f : z k = x k := by omega
        simp only [l,if_pos h,if_pos f]
        omega
      simp only [l,if_neg h]
      split <;> omega
  have := s.low.2 l hl i
  simpa [l,e] using this

noncomputable def liftAt (x : V → ℤ) (j i : V) := if i = j then x j + 1 else max 1 (x i)

omit [Fintype V] in
theorem lift_ok (s : P.State A x) (hz : P.Feas A z)
    (u j : V) (hu : 1 ≤ x u) (uj : u ≠ j)
    (rise : z j > x j) (eq : x u + P.c j = x j + 1) :
    P.Feas (extra (kept A x z) u j) (liftAt x j) := by
  have hx := s.low.1
  have le (i) : x i ≤ liftAt x j i := by
    by_cases h : i = j
    · subst i; simp [liftAt]
    simp [liftAt,h]
  constructor
  · intro i
    refine ⟨(hx.lim i).1.trans (le i),?_⟩
    have := hx.lim i
    have := hz.lim j
    unfold liftAt
    split <;> omega
  · intro i
    have := hx.step i
    have := le i
    have := hx.lim i
    by_cases e : P.p i = j
    · rw [e]
      have hz' := hz.step i
      rw [e] at hz'
      have := hz.lim i
      have := hz.lim j
      have := (P.ok i).1
      have h : 1 ≤ liftAt x j i := by
        have := le i
        have := (P.ok j).1
        have := hx.lim j
        unfold liftAt
        split <;> omega
      by_cases f : P.c i = 1
      · have g : i = j := ((P.ok i).2.2.mp f).symm.trans e
        subst i
        omega
      rw [show liftAt x j j = x j + 1 by simp [liftAt]]
      omega
    rw [show liftAt x j (P.p i) = max 1 (x (P.p i)) by simp [liftAt,e]]
    omega
  · rintro i k (⟨a,g⟩|⟨rfl,rfl⟩)
    · obtain ⟨b,_,t⟩ := s.tight i k a
      have := hz.arc i k a
      have f : i ≠ j := by rintro rfl; omega
      have := le k
      rw [show liftAt x j i = x i by simp [liftAt,f,b]]
      omega
    · simp [liftAt,uj,hu,eq]

end OMA.LinialTwo.Plan

namespace OMA.LinialTwo.Plan
open Finset OMA.S_opg_linial_berge_path_partition_duality
open scoped Classical
variable {V : Type} [Fintype V] {D : Digraph V} (P : Plan D)

variable {A : V → V → Prop} {x : V → ℤ}

/-- A conflict at a marked pair forces a strict increase at the head row.
Rows already at two are never lost. -/
theorem advance (opt : P.Best) (s : P.State A x) {u j : V} (e : D.Adj u (P.p j))
    (ne : u ≠ P.p j) (hu : P.marked x u) (hv : P.marked x (P.p j))
    (eq : x u = x (P.p j)) :
    ∃ B y, P.State B y ∧ x j < y j ∧
      (∀ i, x i = 2 → y i = 2) ∧ (x j = 0 → ∀ i, x i ≤ y i) := by
  have hx := s.low.1
  obtain ⟨a,b,_⟩ := P.mark_eq hx hu
  obtain ⟨d,_,t⟩ := P.mark_eq hx hv
  rw [P.p.symm_apply_apply] at t
  unfold marked at hv
  rw [P.p.symm_apply_apply] at hv
  have key : x u + P.c j = x j + 1 := by omega
  have uj : u ≠ j := by
    rintro rfl
    exact ne ((P.ok u).2.2.mp (by omega)).symm
  have net := P.enlarge s e ne hu (show P.marked x (P.p j) by
    unfold marked; rw [P.p.symm_apply_apply]; exact hv) eq
  obtain ⟨z,hz,zm⟩ := P.least_net opt net
  have old : P.Feas A z := ⟨hz.lim,hz.step,fun i k g => hz.arc i k (.inl g)⟩
  have zx := s.low.2 z old
  have rise : x j < z j := by
    have := zx u
    have := hz.arc u j (.inr ⟨rfl,rfl⟩)
    omega
  let B := extra (kept A x z) u j
  have sub (i k) (g : B i k) : extra A u j i k :=
    g.imp (fun h => h.1) id
  obtain ⟨r,hr,hr'⟩ := net.dag
  have nb : P.Net B := ⟨fun i g => net.diag i (sub i i g),
    fun i k g => net.edge i k (sub i k g),r,hr,fun i k g => hr' i k (sub i k g)⟩
  obtain ⟨y,hy⟩ := P.least_net opt nb
  have kp : P.Feas (kept A x z) y :=
    ⟨hy.1.lim,hy.1.step,fun i k g => hy.1.arc i k (.inl g)⟩
  have low := P.preserve s old kp
  have top := hy.2 _ (P.lift_ok s old u j b uj rise key)
  have new := hy.1.arc u j (.inr ⟨rfl,rfl⟩)
  have blue (hj : x j = 0) (i : V) (hi : 1 ≤ x i) : z i = x i := by
    have bound := P.lift_ok s old u j b uj rise key
    have all : P.Feas (extra A u j) (liftAt x j) := by
      refine ⟨bound.lim,bound.step,?_⟩
      rintro k l (g|g)
      · obtain ⟨pos,_,_⟩ := s.tight _ _ g
        have kn : k ≠ j := by rintro rfl; omega
        have := hx.arc k l g
        rw [show liftAt x j k = x k by simp [liftAt,kn,pos]]
        have hl : x l ≤ liftAt x j l := by
          by_cases h : l = j
          · subst l; simp [liftAt]
          simp [liftAt,h]
        omega
      exact bound.arc _ _ (.inr g)
    have ne' : i ≠ j := by rintro rfl; omega
    simpa [liftAt,ne',hi] using le_antisymm
      (zm _ all i) (show liftAt x j i ≤ z i by simpa [liftAt,ne',hi] using zx i)
  have zu : z u = x u := by
    by_cases hj : x j = 0
    · exact blue hj u b
    have := zx u
    have := hz.arc u j (.inr ⟨rfl,rfl⟩)
    have := hz.lim j
    have := hx.lim j
    have := (P.ok j).1
    omega
  have lu := low u zu
  have yj : y j = x j + 1 := by
    have l := top j
    simp [liftAt] at l
    omega
  refine ⟨B,y,⟨nb,hy,?_⟩,by omega,?_,?_⟩
  · let cap (i : V) := if i = j then x j + 1 else max 1 (P.peak x i)
    have pk (i) : P.peak y i ≤ cap i := by
      apply P.peak_bound
      · intro k
        have hk := top k
        have := P.below x k
        unfold liftAt at hk
        unfold cap
        by_cases e' : k = j
        · rw [if_pos e'] at hk ⊢; exact hk
        rw [if_neg e'] at hk ⊢
        exact hk.trans (max_le_max_left _ (P.below _ _))
      · intro k ck
        have hh := (P.peaks hx k).2.2.1
        by_cases h : k = j
        · subst k
          unfold cap
          have neq : P.p j ≠ j := fun g => by have := (P.ok j).2.2.mpr g; omega
          rw [if_pos rfl,if_neg neq]
          omega
        have : 1 ≤ x j + 1 := by have := hx.lim j; have := (P.ok j).1; omega
        unfold cap
        rw [if_neg h]
        split
        next h' => rw [h'] at hh; omega
        next => omega
    intro i k g
    have bound (v : V) (hv : 1 ≤ x v) (vz : z v = x v) : y v = x v := by
      have n : v ≠ j := by rintro rfl; omega
      have l := top v
      simp [liftAt,n,hv] at l
      exact le_antisymm l (low _ vz)
    have active (v : V) (hv : 1 ≤ x v) (vz : z v = x v)
        (w : x v = P.peak x v) : y v = P.peak y v := by
      have n : v ≠ j := by rintro rfl; omega
      have l := pk v
      rw [show cap v = x v by simp [cap,n,← w,hv]] at l
      exact le_antisymm (P.below y v) (l.trans (bound v hv vz).ge)
    rcases g with ⟨h,az⟩|⟨rfl,rfl⟩
    · obtain ⟨p,m,l⟩ := s.tight i k h
      have := old.arc i k h
      have := zx i
      have := (P.ok k).1
      have iz : z i = x i := by omega
      exact ⟨by rw [bound i p iz]; exact p,active i p iz m,by
        rw [bound i p iz,bound k (by omega) az]; exact l⟩
    · exact ⟨by omega,active _ b zu a,by omega⟩
  · intro i h
    have := hz.lim i
    have := zx i
    have := hy.1.lim i
    have := low i (by omega)
    omega
  · intro hj i
    by_cases hi : 1 ≤ x i
    · exact low i (blue hj i hi)
    have := hy.1.lim i
    have := (P.ok i).1
    omega

end OMA.LinialTwo.Plan

namespace OMA.LinialTwo.Plan
open Finset OMA.S_opg_linial_berge_path_partition_duality
open scoped Classical
variable {V : Type} [Fintype V] {D : Digraph V} (P : Plan D)

def red (x : V → ℤ) : ℤ := ∑ i, if x i = 2 then (1 : ℤ) else 0

theorem stable (opt : P.Best) (loop : ∀ v, ¬D.Adj v v) :
    ∃ x : V → ℤ, (∃ A, P.State A x) ∧
      ∀ i j, P.marked x i → P.marked x j → D.Adj i j → x i ≠ x j := by
  let A₀ : V → V → Prop := fun _ _ => False
  have base : P.Net A₀ :=
    ⟨fun _ h => False.elim h,fun _ _ h => False.elim h,P.rank,P.inc,
      fun _ _ h => False.elim h⟩
  obtain ⟨w,hw⟩ := P.least_net opt base
  have sw : P.State A₀ w := ⟨base,hw,fun _ _ h => False.elim h⟩
  let vals (n : ℤ) := ∃ A x, P.State A x ∧ red x = n
  have bd : ∃ b, ∀ n, vals n → n ≤ b := by
    refine ⟨∑ _ : V, (1 : ℤ),?_⟩
    rintro _ ⟨A,x,_,rfl⟩
    exact sum_le_sum fun i _ => by split <;> omega
  obtain ⟨r,⟨A₁,x₁,s₁,h₁⟩,maxr⟩ :=
    Int.exists_greatest_of_bdd bd ⟨_,A₀,w,sw,rfl⟩
  let vals' (n : ℤ) := ∃ A x, P.State A x ∧ red x = r ∧ (∑ i, x i) = n
  have bd' : ∃ b, ∀ n, vals' n → n ≤ b := by
    refine ⟨∑ _ : V, (2 : ℤ),?_⟩
    rintro _ ⟨A,x,s,_,rfl⟩
    exact sum_le_sum fun i _ => (s.low.1.lim i).2
  obtain ⟨m,⟨A,x,s,hx,hs⟩,maxm⟩ :=
    Int.exists_greatest_of_bdd bd' ⟨_,A₁,x₁,s₁,h₁,rfl⟩
  refine ⟨x,⟨A,s⟩,?_⟩
  intro u v hu hv edge eq
  obtain ⟨j,rfl⟩ := P.p.surjective v
  obtain ⟨B,y,t,lt,pr,all⟩ := P.advance opt s edge
    (fun h => loop _ (h ▸ edge)) hu hv eq
  have ry := maxr _ ⟨_,_,t,rfl⟩
  have mono (i : V) (_ : i ∈ univ) :
      (if x i = 2 then (1 : ℤ) else 0) ≤ (if y i = 2 then 1 else 0) := by
    by_cases e : x i = 2
    · simp [e,pr i e]
    split_ifs <;> omega
  have rfl' : red y = r := le_antisymm ry (hx.ge.trans (show red x ≤ red y from sum_le_sum mono))
  have j0 : x j = 0 := by
    by_contra h
    have := (P.ok j).1
    have := s.low.1.lim j
    have := t.low.1.lim j
    have l : red x < red y :=
      sum_lt_sum mono ⟨j,mem_univ _,by simp [show x j ≠ 2 by omega,show y j = 2 by omega]⟩
    omega
  have l : ∑ i, x i < ∑ i, y i :=
    sum_lt_sum (fun i _ => all j0 i) ⟨j,mem_univ _,lt⟩
  have := maxm _ ⟨_,_,t,rfl',rfl⟩
  omega

theorem colour (opt : P.Best) (loop : ∀ v, ¬D.Adj v v) :
    ∃ (S : Finset V) (c : V → Fin 2), IsProperOn D S c ∧ P.score ≤ (S.card : ℤ) := by
  obtain ⟨x,⟨A,s⟩,ind⟩ := P.stable opt loop
  let S := univ.filter (P.marked x)
  let c : V → Fin 2 := fun i => if x i = 1 then 0 else 1
  refine ⟨S,c,?_,?_⟩
  · intro i hi j hj g same
    have bi := (mem_filter.mp hi).2
    have bj := (mem_filter.mp hj).2
    apply ind i j bi bj g
    have := P.mark_eq s.low.1 bi
    have := P.mark_eq s.low.1 bj
    have := s.low.1.lim i
    have := s.low.1.lim j
    unfold c at same
    split_ifs at same <;> omega
  · let t := P.peak x
    let f (i : V) : ℤ := if P.marked x i then 1 else 0
    have le : ∑ i, (t (P.p i) - t i + P.c i) ≤ ∑ i, f (P.p i) := by
      apply sum_le_sum
      intro i _
      have b : t (P.p i) ≤ t i - P.c i + 1 := (P.peaks s.low.1 i).2.2.2
      simp only [f,marked,P.p.symm_apply_apply]
      change t (P.p i) - t i + P.c i ≤ if t (P.p i) = t i - P.c i + 1 then 1 else 0
      split <;> omega
    rw [sum_add_distrib,sum_sub_distrib,Equiv.sum_comp P.p t,Equiv.sum_comp P.p f,
      sub_self,zero_add] at le
    simpa [score,S,f,← sum_filter] using le

end OMA.LinialTwo.Plan

namespace OMA.LinialTwo.Plan
open Finset OMA.S_opg_linial_berge_path_partition_duality
open scoped Classical
variable {V : Type} [Fintype V] {D : Digraph V} (P : Plan D)

/-- A row of positive cost ends a path. Its height counts preceding zero-cost rows. -/
noncomputable def height (v : V) : ℕ :=
  if _h : P.c (P.p.symm v) = 0 then height (P.p.symm v) + 1 else 0
termination_by P.rank v
decreasing_by simpa using P.inc (P.p.symm v) _h

def back (v : V) (m : ℕ) := (P.p.symm^[m]) v

omit [Fintype V] in
theorem back_height (v : V) (m : ℕ) (h : m ≤ P.height v) :
    P.height (P.back v m) + m = P.height v := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have := ih (by omega)
    have hp : 0 < P.height (P.back v m) := by omega
    have he : P.height (P.back v m) = P.height (P.back v (m+1)) + 1 := by
      rw [height] at hp ⊢
      rw [show P.back v (m+1) = P.p.symm (P.back v m) from Function.iterate_succ_apply' _ _ _]
      split
      next => rfl
      next e => simp [e] at hp
    omega

omit [Fintype V] in
theorem retreat (v : V) (m : ℕ) (h : m + 1 ≤ P.height v) :
    P.c (P.back v (m+1)) = 0 ∧ P.p (P.back v (m+1)) = P.back v m := by
  have hh := P.back_height v m (by omega)
  have hp : 0 < P.height (P.back v m) := by omega
  rw [height] at hp
  rw [show P.back v (m+1) = P.p.symm (P.back v m) from Function.iterate_succ_apply' _ _ _]
  refine ⟨?_, P.p.apply_symm_apply _⟩
  split at hp
  next e => exact e
  next => omega

theorem place (x : V) : ∃ (v : V) (m : ℕ), P.c v ≠ 0 ∧ m ≤ P.height v ∧ P.back v m = x := by
  induction x using (measure (fun v => (∑ i, P.rank i) - P.rank v)).wf.induction with
  | h x ih =>
    by_cases e : P.c x = 0
    · have := P.inc x e
      have hv : P.rank (P.p x) ≤ ∑ i, P.rank i :=
        single_le_sum (f := P.rank) (fun _ _ => Nat.zero_le _) (mem_univ _)
      obtain ⟨v,m,hv',hm,hx⟩ := ih (P.p x) (show (∑ i, P.rank i) - P.rank (P.p x) <
          (∑ i, P.rank i) - P.rank x by omega)
      have next : P.back v (m+1) = x := by
        rw [show P.back v (m+1) = P.p.symm (P.back v m) from Function.iterate_succ_apply' _ _ _,
          hx,P.p.symm_apply_apply]
      have pos : 0 < P.height (P.back v m) := by
        rw [hx,height]
        simp [e]
      have := P.back_height v m hm
      exact ⟨v,m+1,hv',by omega,next⟩
    exact ⟨x,0,e,Nat.zero_le _,rfl⟩

omit [Fintype V] in
theorem unique {v w : V} (a : P.c v ≠ 0) (b : P.c w ≠ 0) (m n : ℕ)
    (hm : m ≤ P.height v) (hn : n ≤ P.height w) (eq : P.back v m = P.back w n) :
    v = w ∧ m = n := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => exact ⟨eq,rfl⟩
    | succ n =>
      change v = _ at eq
      exact (a (eq.symm ▸ (P.retreat w n hn).1)).elim
  | succ m ih =>
    obtain ⟨z,r⟩ := P.retreat v m hm
    cases n with
    | zero =>
      change _ = w at eq
      exact (b (eq ▸ z)).elim
    | succ n =>
      have h := ih n (by omega) (by omega)
        (by rw [← r,eq,(P.retreat w n hn).2])
      exact ⟨h.1,congrArg Nat.succ h.2⟩

end OMA.LinialTwo.Plan

namespace OMA.LinialTwo.Plan
open Finset OMA.S_opg_linial_berge_path_partition_duality
open scoped Classical
variable {V : Type} [Fintype V] {D : Digraph V} (P : Plan D)

theorem partition :
    ∃ (N : ℕ) (len : Fin N → ℕ) (p : ∀ j, Fin (len j + 1) → V),
      (∀ j, IsDirectedPath D (p j)) ∧
      (∀ v, ∃! x : (Σ j, Fin (len j + 1)), p x.1 x.2 = v) ∧
      (∑ j, (min (len j + 1) 2 : ℕ) : ℤ) ≤ P.score := by
  let S := univ.filter (fun v => P.c v ≠ 0)
  let N := Fintype.card S
  let e : Fin N ≃ S := (Fintype.equivFin S).symm
  let f (i : Fin N) := (e i).val
  have nz i : P.c (f i) ≠ 0 := (mem_filter.mp (e i).property).2
  let len i := P.height (f i)
  let p := fun i (k : Fin (len i + 1)) => P.back (f i) (len i - k.val)
  have inj : Function.Injective (fun x : (Σ i, Fin (len i + 1)) => p x.1 x.2) := by
    rintro ⟨i,k⟩ ⟨j,l⟩ eq
    obtain ⟨h,g⟩ := P.unique (nz i) (nz j) (len i - k.val) (len j - l.val)
      (Nat.sub_le _ _) (Nat.sub_le _ _) eq
    have he : i = j := e.injective (Subtype.ext h)
    subst j
    have kl : k = l := Fin.ext (by omega)
    subst l
    rfl
  refine ⟨N,len,p,?_,?_,?_⟩
  · intro i
    refine ⟨fun k l h => ?_,?_⟩
    · have eq := inj (a₁ := ⟨i,k⟩) (a₂ := ⟨i,l⟩) h
      exact eq_of_heq (Sigma.mk.inj eq).2
    intro k
    let m := len i - k.succ.val
    have hm : m + 1 ≤ P.height (f i) := by
      change m + 1 ≤ len i
      simp only [m,Fin.val_succ]
      omega
    obtain ⟨a,b⟩ := P.retreat (f i) m hm
    have adj := (P.ok _).2.1 a
    rw [b] at adj
    have off : len i - k.castSucc.val = m + 1 := by
      simp only [m,Fin.val_succ,Fin.val_castSucc]
      omega
    unfold p
    rw [off]
    exact adj
  · intro v
    obtain ⟨t,m,nt,hm,h⟩ := P.place v
    obtain ⟨j,hj⟩ := e.surjective ⟨t,mem_filter.mpr ⟨mem_univ _,nt⟩⟩
    have fe : f j = t := congrArg Subtype.val hj
    have le : len j = P.height t := congrArg P.height fe
    let k : Fin (len j + 1) := ⟨len j - m, by omega⟩
    have eq : p j k = v := by
      have off : len j - k.val = m := Nat.sub_sub_self (le ▸ hm)
      unfold p
      rw [off,fe,h]
    exact ⟨⟨j,k⟩,eq,fun y hy => inj (hy.trans eq.symm)⟩
  · have total : ∑ i, P.c (f i) = P.score := by
      calc
        _ = ∑ i : S, P.c i := Equiv.sum_comp e (fun i => P.c i)
        _ = ∑ i ∈ S, P.c i := Finset.sum_coe_sort S P.c
        _ = _ := sum_subset (subset_univ _) (by
          intro i _ h
          by_contra ne
          exact h (mem_filter.mpr ⟨mem_univ _,ne⟩))
    rw [← total]
    push_cast
    apply sum_le_sum
    intro i _
    have := nz i
    have := (P.ok (f i)).1
    by_cases one : P.c (f i) = 1
    · have fix := (P.ok _).2.2.mp one
      have inv : P.p.symm (f i) = f i := P.p.symm_apply_eq.mpr fix.symm
      have lh : len i = 0 := by
        change P.height (f i) = 0
        rw [height]
        simp [inv,one]
      simp [lh,one]
    omega

end OMA.LinialTwo.Plan

theorem OMA.solution : OMA.R_opg_linial_berge_path_partition_duality_R1_H2_R2.H1 := by
  intro n _ D loop _ _ _
  obtain ⟨P,opt⟩ := OMA.LinialTwo.Plan.exists_best D
  obtain ⟨S,c,hc,card⟩ := P.colour opt loop
  obtain ⟨N,len,p,hp,uniq,cost⟩ := P.partition
  refine ⟨N,len,p,hp,uniq,S,c,hc,?_⟩
  exact_mod_cast cost.trans card
