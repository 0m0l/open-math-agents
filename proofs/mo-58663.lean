import OMAStatements.S_mo_58663
import Mathlib

/-! Sparse cubature, universal unbiasedness, and independent pairings. Credit: @seionwon. -/

open OMA.S_mo_58663 Finset
namespace SparseCubature

theorem avg_congr {I : Type} [Fintype I] {f g : I → ℝ} (h : ∀ i, f i=g i) :
    avg f=avg g := congrArg avg (funext h)

theorem avg_reindex {I J : Type} [Fintype I] [Fintype J] (e : I ≃ J) (g : J → ℝ) :
    avg (fun i => g (e i))=avg g := by
  rw [avg,avg,Fintype.card_congr e,e.sum_comp]

theorem avg_const {I : Type} [Fintype I] [Nonempty I] (c : ℝ) :
    avg (fun _ : I => c)=c := by
  have h : (Fintype.card I:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [avg, nsmul_eq_mul, mul_div_cancel_left₀, h]

theorem avg_sub {I : Type} [Fintype I] (f g : I → ℝ) :
    avg (fun i => f i-g i)=avg f-avg g := by simp [avg,sum_sub_distrib,sub_div]

theorem avg_add {I : Type} [Fintype I] (f g : I → ℝ) :
    avg (fun i => f i+g i)=avg f+avg g := by simp [avg,sum_add_distrib,add_div]

theorem avg_mul {I : Type} [Fintype I] (c : ℝ) (f : I → ℝ) :
    avg (fun i => c*f i)=c*avg f := by rw [avg,avg,←mul_sum,mul_div_assoc]

theorem avg_div {I : Type} [Fintype I] (f : I → ℝ) (c : ℝ) :
    avg (fun i => f i/c)=avg f/c := by
  simp only [avg,←sum_div];ring

theorem avg_sum {I J : Type} [Fintype I] [Fintype J] (f : I → J → ℝ) :
    avg (fun i => ∑ j, f i j)=∑ j, avg (fun i => f i j) := by
  simp only [avg,←sum_div];rw [sum_comm]

theorem avg_comm {I J : Type} [Fintype I] [Fintype J] (f : I → J → ℝ) :
    avg (fun i => avg (f i))=avg (fun j => avg (fun i => f i j)) := by
  simp only [avg,←sum_div];rw [sum_comm];ring

theorem variance_identity {I : Type} [Fintype I] [Nonempty I] (f : I → ℝ) (a : ℝ) :
    avg (fun i => (f i-a)^2)=(avg f-a)^2+avg (fun i => (f i-avg f)^2) := by
  have h := avg_congr (f := fun i => (f i-a)^2)
    (g := fun i => (f i-avg f)^2 + (2*(avg f-a))*(f i-avg f) + (avg f-a)^2) (fun i => by ring)
  rw [h,avg_add,avg_add,avg_mul,avg_sub,avg_const,sub_self,mul_zero,add_zero,avg_const,add_comm]

theorem compress (d n q : ℕ) (x : Fin (n+1) → Point d) (φ : Point d → Fin q → ℝ) :
    ∃ k : ℕ, k ≤ q+1 ∧ ∃ (s : Fin k → Fin (n+1)) (w : Fin k → ℝ),
      (∀ j, 0 < w j) ∧ (∑ j, w j)=1 ∧
      ∀ t, (∑ j, w j*φ (x (s j)) t)=avg (fun i => φ (x i) t) := by
  classical
  let v (i : Fin (n+1)) := φ (x i)
  let u : ℝ := ((n+1:ℕ):ℝ)⁻¹
  have hu : (∑ _i : Fin (n+1),u)=1 := by
    have hn : (↑n+1:ℝ) ≠ 0 := by positivity
    simp [u,nsmul_eq_mul,hn]
  have hc : (∑ i, u • v i) ∈ convexHull ℝ (Set.range v) :=
    (convex_convexHull ℝ _).sum_mem (fun _ _ => by dsimp [u];positivity) hu
      (fun i _ => subset_convexHull ℝ _ (Set.mem_range_self i))
  obtain ⟨ι,fi,z,w,hz,hi,hw,hs,he⟩ := eq_pos_convex_span_of_mem_convexHull hc
  let _ := fi
  choose s hsz using fun j => hz (Set.mem_range_self j)
  let e := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι,?_,fun j => s (e j),fun j => w (e j),fun j => hw _,?_,?_⟩
  · have h := (vectorSpan ℝ (Set.range z)).finrank_le
    have dim : Module.finrank ℝ (Fin q → ℝ)=q := by simp
    rw [dim] at h
    exact hi.card_le_finrank_succ.trans (Nat.add_le_add_right h 1)
  · simpa only [e.sum_comp] using hs
  · intro t
    have hval := congrFun he t
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hval
    calc
      _ = ∑ j : ι, w j*(z j t) := by
        rw [← e.sum_comp (fun j => w j*(z j t))]
        apply sum_congr rfl
        intro j _
        change w (e j)*(v (s (e j)) t)=_
        rw [hsz]
      _ = ∑ i, u * (v i t) := hval
      _ = _ := by rw [←mul_sum];simp [u,v,avg,div_eq_mul_inv,mul_comm]

theorem avg_product_first {I J : Type} [Fintype I] [Fintype J] [Nonempty J] (g : I → ℝ) :
    avg (fun p : I × J => g p.1)=avg g := by
  have h : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [avg,Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ←Finset.mul_sum,Fintype.card_prod,Nat.cast_mul]
  rw [mul_comm (Fintype.card I : ℝ),mul_div_mul_left _ _ h]

theorem avg_eval {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [Nonempty J]
    (i : I) (g : J → ℝ) : avg (fun f : I → J => g (f i))=avg g := by
  exact (avg_reindex (Equiv.funSplitAt i J) (fun p => g p.1)).trans (avg_product_first g)

noncomputable def restricted {I : Type} [Fintype I] [DecidableEq I] (t : Finset I) :
    {f : I → I // (univ.image f) ⊆ t} ≃ (I → ↥t) where
  toFun f i := ⟨f.val i,f.property (mem_image_of_mem _ (mem_univ i))⟩
  invFun g := ⟨fun i => (g i).val, image_subset_iff.mpr (fun i _ => (g i).property)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem onto_iff {I : Type} [Fintype I] [DecidableEq I] (f : I → I) :
    univ.image f=univ ↔ Function.Surjective f := by
  constructor
  · intro h y
    have hy : y ∈ univ.image f := by rw [h];exact mem_univ _
    obtain ⟨i,_,hi⟩ := mem_image.mp hy
    exact ⟨i,hi⟩
  · exact image_univ_of_surjective

noncomputable def fullSupport {I : Type} [Fintype I] [DecidableEq I] :
    {f : I → I // univ.image f=univ} ≃ Equiv.Perm I where
  toFun f := Equiv.ofBijective f.val (Finite.surjective_iff_bijective.mp ((onto_iff f.val).mp f.property))
  invFun e := ⟨e,image_univ_of_surjective e.surjective⟩
  left_inv _ := rfl
  right_inv _ := by ext i;rfl

/-- Inclusion-exclusion extracts permutations from independent resampling. -/
theorem sum_over_permutations {I : Type} [Fintype I] [DecidableEq I]
    (F : (I → I) → ℝ) (h : ∀ t : Finset I, (∑ g : I → ↥t,F (fun i => (g i).val))=0) :
    (∑ p : Equiv.Perm I, F p)=0 := by
  classical
  let S (t : Finset I) := ∑ f : I → I with univ.image f=t,F f
  have hpartial (t : Finset I) : (∑ u ∈ t.powerset,S u)=0 := by
    dsimp only [S]
    rw [sum_fiberwise_eq_sum_filter]
    have eq : (univ.filter (fun f : I → I => univ.image f ∈ t.powerset))=
        (univ.filter (fun f : I → I => univ.image f ⊆ t)) := by ext x;simp
    rw [eq,Finset.sum_subtype _ (p := fun f : I → I => univ.image f ⊆ t) (by simp) F]
    exact ((Fintype.sum_equiv (restricted t) _ (fun g => F (fun i => (g i).val)) (fun _ => rfl))).trans (h t)
  have hexact (t : Finset I) : S t=0 := by
    induction t using Finset.strongInductionOn with
    | _ t ih =>
      have alone : (∑ u ∈ t.powerset,S u)=S t := Finset.sum_eq_single t
        (fun u hu hu' => ih u (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hu,hu'⟩))
        (fun hn => (hn (mem_powerset.mpr (Subset.rfl))).elim)
      exact alone.symm.trans (hpartial t)
  have hfinal := hexact univ
  dsimp only [S] at hfinal
  rw [Finset.sum_subtype _ (p := fun f : I → I => univ.image f=univ) (by simp) F] at hfinal
  exact ((Fintype.sum_equiv fullSupport _ (fun p => F p) (fun _ => rfl))).symm.trans hfinal

theorem unbiased_symmetrization {X : Type} {n : ℕ} (φ : X → ℝ) (T : (Fin (n+1) → X) → ℝ)
    (h : finiteUnbiased φ T) (x : Fin (n+1) → X) :
    avg (fun p : Equiv.Perm (Fin (n+1)) => T (x ∘ p))=avg (fun i => φ (x i)) := by
  classical
  let G (y : Fin (n+1) → X) := T y - avg (fun i => φ (y i))
  let F (f : Fin (n+1) → Fin (n+1)) := G (x ∘ f)
  have hpop (J : Type) [Fintype J] [Nonempty J] (v : J → X) :
      avg (fun f : Fin (n+1) → J => G (v ∘ f))=0 := by
    dsimp only [G]
    rw [avg_sub,avg_comm]
    have eval (i : Fin (n+1)) : avg (fun f : Fin (n+1) → J => φ ((v ∘ f) i))=avg (fun j => φ (v j)) :=
      avg_eval i (fun j => φ (v j))
    simp only [eval,avg_const]
    exact sub_eq_zero.mpr (h J v)
  have perm := sum_over_permutations F (by
    intro t
    by_cases ht : t.Nonempty
    · let _ : Nonempty ↥t := Finset.nonempty_coe_sort.mpr ht
      have hzero := hpop ↥t (fun z => x z.val)
      rw [avg,div_eq_zero_iff] at hzero
      rcases hzero with hl|hr
      · exact hl
      · exact ((by exact_mod_cast Fintype.card_ne_zero : (Fintype.card (Fin (n+1) → ↥t):ℝ) ≠ 0) hr).elim
    · have _ : IsEmpty (Fin (n+1) → ↥t) := ⟨fun f => ht ⟨(f 0).val,(f 0).property⟩⟩
      exact Finset.sum_of_isEmpty _)
  have hz : avg (fun p : Equiv.Perm (Fin (n+1)) => F p)=0 := by simp [avg,perm]
  have hp (p : Equiv.Perm (Fin (n+1))) : avg (fun i => φ ((x ∘ p) i))=avg (fun i => φ (x i)) :=
    avg_reindex p (fun i => φ (x i))
  dsimp only [F,G] at hz
  simp only [hp,avg_sub,avg_const,sub_eq_zero] at hz
  exact hz

theorem orbit_mean {G J : Type} [Fintype G] [Nonempty G] [Fintype J] [Nonempty J]
    (act : G → Equiv.Perm J) (f : J → ℝ) (i : J)
    (h : ∀ j, avg (fun g => f (act g i))=avg (fun g => f (act g j))) :
    avg (fun g => f (act g i))=avg f := by
  calc
    _ = avg (fun _ : J => avg (fun g => f (act g i))) := (avg_const _).symm
    _ = avg (fun j : J => avg (fun g => f (act g j))) := avg_congr h
    _ = avg (fun g : G => avg (fun j => f (act g j))) := avg_comm _
    _ = avg (fun _ : G => avg f) := avg_congr (fun g => avg_reindex (act g) f)
    _ = _ := avg_const _

theorem perm_mean {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (f : I → ℝ) (i : I) :
    avg (fun p : Equiv.Perm I => f (p i))=avg f := by
  apply orbit_mean (fun p : Equiv.Perm I => p)
  intro j
  let e := Equiv.swap i j
  have h := avg_reindex (Equiv.mulRight e) (fun p : Equiv.Perm I => f (p i))
  simpa [e,Equiv.Perm.mul_apply] using h.symm

abbrev Off (I : Type) := {s : I × I // s.1 ≠ s.2}

def offAction {I : Type} (p : Equiv.Perm I) : Equiv.Perm (Off I) :=
  Equiv.Perm.subtypePerm (p.prodCongr p) (fun u => by change (p u.1 ≠ p u.2) ↔ _;simp)

theorem double_transitive {I : Type} [DecidableEq I] (s t : Off I) :
    ∃ p : Equiv.Perm I, offAction p s=t := by
  let e := Equiv.swap s.val.1 t.val.1
  have e1 : e s.val.1=t.val.1 := Equiv.swap_apply_left _ _
  have e2 : e s.val.2 ≠ t.val.1 := fun he => s.property ((e.injective (he.trans e1.symm)).symm)
  let g := Equiv.swap (e s.val.2) t.val.2
  have g1 : g t.val.1=t.val.1 := Equiv.swap_apply_of_ne_of_ne e2.symm t.property
  refine ⟨e.trans g,Subtype.ext (Prod.ext ?_ ?_)⟩
  · change g (e s.val.1)=t.val.1
    rw [e1,g1]
  · change g (e s.val.2)=t.val.2
    exact Equiv.swap_apply_left _ _

theorem perm_off_mean {I : Type} [Fintype I] [DecidableEq I] (f : Off I → ℝ) (s : Off I) :
    avg (fun p : Equiv.Perm I => f (offAction p s))=avg f := by
  let _ : Nonempty (Off I) := ⟨s⟩
  apply orbit_mean offAction
  intro t
  obtain ⟨e,he⟩ := double_transitive s t
  subst t
  exact (avg_reindex (Equiv.mulRight e) (fun p : Equiv.Perm I => f (offAction p s))).symm

theorem sum_skip {I : Type} [Fintype I] [DecidableEq I] (i : I) (f : I → ℝ) :
    (∑ j, if i ≠ j then f j else 0)=(∑ j,f j)-f i := by
  calc
    _ = ∑ j, (f j - if i=j then f i else 0) := sum_congr rfl (fun j _ => by by_cases h : i=j <;> simp [h])
    _ = _ := by simp [sum_sub_distrib]

theorem sum_off {I : Type} [Fintype I] [DecidableEq I] (f : I → I → ℝ) :
    (∑ s : Off I,f s.val.1 s.val.2)=(∑ i, ∑ j, f i j)-(∑ i,f i i) := by
  classical
  let P (u : I × I) := u.1 ≠ u.2
  calc
    _ = ∑ u : I × I with P u, f u.1 u.2 := (Finset.sum_subtype _ (p := P) (by simp) _).symm
    _ = ∑ i, ∑ j, if i ≠ j then f i j else 0 := by rw [sum_filter,Fintype.sum_prod_type]
    _ = _ := by simp only [sum_skip,sum_sub_distrib]

theorem off_card (m : ℕ) : (Fintype.card (Off (Fin m)) : ℝ)=(m:ℝ)*((m:ℝ)-1) := by
  have h := sum_off (I := Fin m) (fun _ _ => (1:ℝ))
  simpa [nsmul_eq_mul,mul_sub] using h

theorem off_product {m : ℕ} (i j : Fin m) (h : i ≠ j) (f g : Fin m → ℝ) :
    avg (fun p : Equiv.Perm (Fin m) => f (p i)*g (p j)) =
      ((∑ k, f k)*(∑ k,g k)-∑ k,f k*g k)/((m:ℝ)*((m:ℝ)-1)) := by
  let s : Off (Fin m) := ⟨(i,j),h⟩
  have a := perm_off_mean (fun u : Off (Fin m) => f u.val.1*g u.val.2) s
  calc
    _ = avg (fun u : Off (Fin m) => f u.val.1*g u.val.2) := a
    _ = _ := by rw [avg,off_card,sum_off (fun i j => f i*g j),sum_mul_sum]

theorem sum_zero_from_avg {I : Type} [Fintype I] [Nonempty I] {f : I → ℝ} (h : avg f=0) :
    (∑ i, f i)=0 := by
  rcases div_eq_zero_iff.mp h with h|h
  · exact h
  · exact ((by exact_mod_cast Fintype.card_ne_zero : (Fintype.card I:ℝ) ≠ 0) h).elim

theorem interaction_rows {m : ℕ} [Nonempty (Fin m)] (H : Fin m → Fin m → ℝ) (i : Fin m) :
    (∑ j,interaction H i j)=0 := by
  apply sum_zero_from_avg
  change avg (fun j => H i j - avg (H i) - avg (fun k => H k j) + crossMean H)=0
  simp only [avg_add,avg_sub,avg_const,sub_self]
  rw [←avg_comm H];change 0-crossMean H+crossMean H=0
  ring

theorem interaction_cols {m : ℕ} [Nonempty (Fin m)] (H : Fin m → Fin m → ℝ) (j : Fin m) :
    (∑ i,interaction H i j)=0 := by
  apply sum_zero_from_avg
  simp only [interaction,avg_add,avg_sub,avg_const,crossMean]
  ring

theorem paired_mean {m : ℕ} [Nonempty (Fin m)] (H : Fin m → Fin m → ℝ) :
    avg (fun p : Equiv.Perm (Fin m) => paired H p)=crossMean H := by
  unfold paired crossMean
  rw [avg_comm]
  exact avg_congr (fun i => perm_mean (H i) i)

theorem paired_centered {m : ℕ} [Nonempty (Fin m)] (H : Fin m → Fin m → ℝ) (p : Equiv.Perm (Fin m)) :
    paired H p-crossMean H=avg (fun i => interaction H i (p i)) := by
  have hp := avg_reindex p (fun j => avg (fun i => H i j))
  simp only [interaction,avg_add,avg_sub,avg_const]
  rw [hp,←avg_comm H]
  change paired H p-crossMean H=(paired H p-crossMean H)-crossMean H+crossMean H
  ring

theorem permutation_sum_variance {m : ℕ} (hm : 2 ≤ m) (R : Fin m → Fin m → ℝ)
    (hr : ∀ i, (∑ j,R i j)=0) (hc : ∀ j, (∑ i,R i j)=0) :
    avg (fun p : Equiv.Perm (Fin m) => (∑ i, R i (p i))^2) =
      (∑ i, ∑ j, (R i j)^2)/((m:ℝ)-1) := by
  classical
  have hm1 : 1 < (m:ℝ) := by exact_mod_cast (show 1 < m by omega)
  have hm0 : (m:ℝ) ≠ 0 := by linarith
  have hm2 : (m:ℝ)-1 ≠ 0 := by linarith
  have _ : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
  let C (i j : Fin m) := ∑ k,R i k*R j k
  have cs (i : Fin m) : (∑ j,C i j)=0 := by
    dsimp only [C];rw [sum_comm];simp only [←mul_sum,hc,mul_zero,sum_const_zero]
  have cov (i j : Fin m) :
      avg (fun p : Equiv.Perm (Fin m) => R i (p i)*R j (p j)) =
        (if i=j then C i i/(m:ℝ) else 0) -
        (if i ≠ j then C i j/((m:ℝ)*((m:ℝ)-1)) else 0) := by
    by_cases e : i=j
    · subst j
      simpa [C,avg] using perm_mean (fun k => R i k * R i k) i
    · rw [off_product i j e,hr,hr]
      simp [e,C,neg_div]
  have rows (i : Fin m) :
      (∑ j, avg (fun p : Equiv.Perm (Fin m) => R i (p i)*R j (p j)))=
        C i i/((m:ℝ)-1) := by
    simp only [cov,sum_sub_distrib,Finset.sum_ite_eq,mem_univ,if_true,sum_skip,←sum_div,cs]
    field_simp
    ring
  calc
    _ = avg (fun p : Equiv.Perm (Fin m) => ∑ i, ∑ j, R i (p i)*R j (p j)) :=
      avg_congr (fun p => by rw [pow_two,sum_mul_sum])
    _ = ∑ i, (∑ j, avg (fun p : Equiv.Perm (Fin m) => R i (p i)*R j (p j))) := by
      simp only [avg_sum]
    _ = _ := by simp only [rows,←sum_div,C,pow_two]

theorem pairing_error {m : ℕ} (hm : 2 ≤ m) (H : Fin m → Fin m → ℝ) (a : ℝ) :
    avg (fun p : Equiv.Perm (Fin m) => (paired H p-a)^2) =
      (crossMean H-a)^2 +(∑ i,∑ j,(interaction H i j)^2)/((m:ℝ)^2*((m:ℝ)-1)) := by
  have _ : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
  rw [variance_identity (paired H) a,paired_mean]
  congr 1
  let R := interaction H
  calc
    _ = avg (fun p : Equiv.Perm (Fin m) => (∑ i,R i (p i))^2/(m:ℝ)^2) :=
      avg_congr (fun p => by rw [paired_centered];simp only [avg,Fintype.card_fin,div_pow];rfl)
    _ = _ := by
      rw [avg_div,permutation_sum_variance hm R (interaction_rows H) (interaction_cols H)]
      rw [div_div,mul_comm ((m:ℝ)-1)]

/-- Interchanging a fresh label with one sample coordinate is an involution. -/
def updateSwap {I J : Type} [DecidableEq I] (i : I) : Equiv.Perm ((I → J) × J) where
  toFun u := (Function.update u.1 i u.2,u.1 i)
  invFun u := (Function.update u.1 i u.2,u.1 i)
  left_inv u := by ext <;> simp
  right_inv u := by ext <;> simp

theorem avg_product {I J : Type} [Fintype I] [Fintype J] (f : I → J → ℝ) :
    avg (fun u : I × J => f u.1 u.2)=avg (fun i => avg (f i)) := by
  simp only [avg,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,←sum_div,div_div]
  rw [mul_comm (Fintype.card I : ℝ)]

theorem avg_replace {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [Nonempty J]
    (i : I) (F : (I → J) → ℝ) :
    avg (fun x : I → J => avg (fun u : J => F (Function.update x i u)))=avg F := by
  rw [←avg_product]
  exact (avg_reindex (updateSwap i) (fun u => F u.1)).trans (avg_product_first F)

theorem avg_replace_zero {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [Nonempty J]
    (i : I) (F : (I → J) → ℝ)
    (h : ∀ x, avg (fun u : J => F (Function.update x i u))=0) : avg F=0 := by
  rw [←avg_replace i F]
  exact (avg_congr h).trans (avg_const 0)

theorem avg_iid_pair {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [Nonempty J]
    (i k : I) (hik : i ≠ k) (f : J → J → ℝ) :
    avg (fun x : I → J => f (x i) (x k))=avg (fun u => avg (f u)) := by
  rw [←avg_replace k]
  simp only [Function.update_of_ne hik,Function.update_self]
  exact avg_eval i (fun u => avg (f u))

theorem sym_swap {b : ℕ} (H : PairTable b) (i j : Fin (b+1)) :
    symTest H j i=symTest H i j := by simp only [symTest,add_comm]

theorem sym_grand {b : ℕ} (H : PairTable b) :
    avg (fun i => avg (symTest H i))=crossMean H := by
  change avg (fun i => avg (fun j => (H i j+H j i)/2))=_
  simp only [avg_div,avg_add,←avg_comm H]
  change (crossMean H+crossMean H)/2=crossMean H
  ring

theorem projection_zero {b : ℕ} (H : PairTable b) : avg (projection H)=0 := by
  change avg (fun i => avg (symTest H i)-crossMean H)=0
  rw [avg_sub,avg_const,sym_grand,sub_self]

theorem residual_swap {b : ℕ} (H : PairTable b) (i j : Fin (b+1)) :
    residual H j i=residual H i j := by
  dsimp [OMA.S_mo_58663.residual];rw [sym_swap H j i];ring

theorem residual_zero {b : ℕ} (H : PairTable b) (i : Fin (b+1)) : avg (residual H i)=0 := by
  change avg (fun j => symTest H i j-crossMean H-projection H i-projection H j)=0
  rw [avg_sub,avg_sub,avg_sub,avg_const,avg_const,projection_zero]
  dsimp only [projection];ring

theorem linear_zero {b : ℕ} (H : PairTable b) (η : ℝ) : avg (linearTerm H η)=0 := by
  change avg (fun i => (1-η)*(H i i-jointMean H)+2*η*projection H i)=0
  rw [avg_add,avg_mul,avg_mul,avg_sub,avg_const,projection_zero]
  change (1-η)*(jointMean H-jointMean H)+2*η*0=0
  ring

theorem avg_mul_right {I : Type} [Fintype I] (f : I → ℝ) (c : ℝ) :
    avg (fun i => f i*c)=avg f*c := by
  simpa only [mul_comm c] using avg_mul c f

theorem avg_products {I J : Type} [Fintype I] [Fintype J] (f : I → ℝ) (g : J → ℝ) :
    avg (fun i => avg (fun j => f i*g j))=avg f*avg g := by simp only [avg_mul,avg_mul_right]

theorem mix_moment {I J X : Type} [Fintype I] [Fintype J] [Fintype X]
    (f : I → X → ℝ) (g : J → X → ℝ) :
    avg (fun x => avg (fun i => f i x)*avg (fun j => g j x)) =
      avg (fun i => avg (fun j => avg (fun x => f i x*g j x))) := by
  calc
    _ = avg (fun x => avg (fun i => avg (fun j => f i x*g j x))) :=
      avg_congr (fun x => (avg_products _ _).symm)
    _ = avg (fun i => avg (fun x => avg (fun j => f i x*g j x))) := avg_comm _
    _ = _ := avg_congr (fun _ => avg_comm _)

theorem avg_at {I : Type} [Fintype I] [DecidableEq I] (i : I) (v : ℝ) :
    avg (fun j => if i=j then v else 0)=v/(Fintype.card I:ℝ) := by simp [avg]

def flipOff {I : Type} (s : Off I) : Off I := ⟨(s.val.2,s.val.1),s.property.symm⟩

theorem off_left {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Nonempty (Off I)]
    (f : I → ℝ) : avg (fun s : Off I => f s.val.1)=avg f := by
  let s := Classical.choice (inferInstance : Nonempty (Off I))
  exact (perm_off_mean (fun u : Off I => f u.val.1) s).symm.trans (perm_mean f s.val.1)

theorem off_right {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Nonempty (Off I)]
    (f : I → ℝ) : avg (fun s : Off I => f s.val.2)=avg f := by
  let s := Classical.choice (inferInstance : Nonempty (Off I))
  exact (perm_off_mean (fun u : Off I => f u.val.2) s).symm.trans (perm_mean f s.val.2)

noncomputable def sampleLinear {I J : Type} [Fintype I] (L : J → ℝ) (x : I → J) :=
  avg (fun i => L (x i))
noncomputable def sampleQuadratic {I J : Type} [Fintype I] [DecidableEq I] (K : J → J → ℝ) (x : I → J) :=
  avg (fun s : Off I => K (x s.val.1) (x s.val.2))

theorem linear_moments {I J : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype J] [Nonempty J] (L : J → ℝ) (h : avg L=0) :
    avg (fun x : I → J => sampleLinear L x)=0 ∧
    avg (fun x : I → J => (sampleLinear L x)^2)=avg (fun u => (L u)^2)/(Fintype.card I:ℝ) := by
  constructor
  · unfold sampleLinear
    rw [avg_comm]
    simp only [avg_eval,h,avg_const]
  · have cv (i j : I) : avg (fun x : I → J => L (x i)*L (x j))=
        if i=j then avg (fun u => (L u)^2) else 0 := by
      by_cases e : i=j
      · subst j
        simpa [pow_two] using avg_eval i (fun u => L u*L u)
      · rw [if_neg e,avg_iid_pair i j e (fun u v => L u*L v),avg_products,h,zero_mul]
    simp only [pow_two,sampleLinear,mix_moment]
    simp_rw [cv]
    simp only [avg_at,avg_const,pow_two]

theorem off_mean {I J : Type} [Fintype I] [DecidableEq I] [Nonempty (Off I)]
    [Fintype J] [Nonempty J] (K : J → J → ℝ) (hr : ∀ u, avg (K u)=0) :
    avg (fun x : I → J => sampleQuadratic K x)=0 := by
  unfold sampleQuadratic
  rw [avg_comm]
  have he (s : Off I) : avg (fun x : I → J => K (x s.val.1) (x s.val.2))=0 := by
    rw [avg_iid_pair _ _ s.property K]
    simp only [hr,avg_const]
  simp only [he,avg_const]

/-- A variable used just once integrates away from any factor independent of it. -/
theorem exclusive_zero {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [Nonempty J]
    (K : J → J → ℝ) (hr : ∀ u, avg (K u)=0) (i j : I) (hij : i ≠ j)
    (F : (I → J) → ℝ) (hf : ∀ (x : I → J) (u : J), F (Function.update x j u)=F x) :
    avg (fun x : I → J => K (x i) (x j)*F x)=0 := by
  apply avg_replace_zero j
  intro x
  simp only [Function.update_of_ne hij,Function.update_self,hf,avg_mul_right,hr,zero_mul]

theorem mixed_orthogonal {I J : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    [Nonempty (Off I)] [Fintype J] [Nonempty J] (K : J → J → ℝ)
    (hr : ∀ u, avg (K u)=0) (hs : ∀ u v, K v u=K u v) (L : J → ℝ) :
    avg (fun x : I → J => sampleQuadratic K x*sampleLinear L x)=0 := by
  have vanish (s : Off I) (i : I) :
      avg (fun x : I → J => K (x s.val.1) (x s.val.2)*L (x i))=0 := by
    by_cases e : i=s.val.2
    · subst i
      have h := exclusive_zero K hr s.val.2 s.val.1 s.property.symm
        (fun x => L (x s.val.2)) (fun x u => by simp [Function.update_of_ne s.property.symm])
      exact (avg_congr (fun x : I → J => congrArg (fun z => z*L (x s.val.2))
        (hs (x s.val.2) (x s.val.1)))).trans h
    · exact exclusive_zero K hr _ _ s.property (fun x => L (x i))
        (fun x u => by rw [Function.update_of_ne e])
  simp only [sampleQuadratic,sampleLinear,mix_moment,vanish,avg_const]

theorem quadratic_moments {I J : Type} [Fintype I] [DecidableEq I] [Nonempty (Off I)]
    [Fintype J] [Nonempty J] (K : J → J → ℝ)
    (hr : ∀ u, avg (K u)=0) (hs : ∀ u v, K v u=K u v) :
    avg (fun x : I → J => (sampleQuadratic K x)^2)=
      2*avg (fun u => avg (fun v => (K u v)^2))/(Fintype.card (Off I):ℝ) := by
  let V := avg (fun u => avg (fun v => (K u v)^2))
  have diag (s : Off I) : avg (fun x : I → J => K (x s.val.1) (x s.val.2)*K (x s.val.1) (x s.val.2))=V :=
    (avg_iid_pair _ _ s.property (fun u v => K u v*K u v)).trans (by simp [V,pow_two])
  have vanish (s t : Off I) (hst : s ≠ t) (hsf : flipOff s ≠ t) :
      avg (fun x : I → J => K (x s.val.1) (x s.val.2)*K (x t.val.1) (x t.val.2))=0 := by
    have free : (t.val.1 ≠ s.val.2 ∧ t.val.2 ≠ s.val.2) ∨
        (t.val.1 ≠ s.val.1 ∧ t.val.2 ≠ s.val.1) := by
      by_contra! hn
      by_cases e : t.val.1=s.val.1
      · have e' : t.val.1 ≠ s.val.2 := e ▸ s.property
        exact hst (Subtype.ext (Prod.ext e.symm (hn.1 e').symm))
      · have e' := hn.2 e
        by_cases a : t.val.1=s.val.2
        · exact hsf (Subtype.ext (Prod.ext a.symm e'.symm))
        · exact s.property (e'.symm.trans (hn.1 a))
    rcases free with h|h
    · exact exclusive_zero K hr _ _ s.property (fun x => K (x t.val.1) (x t.val.2))
        (fun x u => by simp [Function.update_of_ne h.1,Function.update_of_ne h.2])
    · have h' := exclusive_zero K hr _ _ s.property.symm (fun x => K (x t.val.1) (x t.val.2))
          (fun x u => by simp [Function.update_of_ne h.1,Function.update_of_ne h.2])
      exact (avg_congr (fun x : I → J => congrArg (fun z => z*K (x t.val.1) (x t.val.2)) (hs (x s.val.2) (x s.val.1)))).trans h'
  have cv (s t : Off I) : avg (fun x : I → J => K (x s.val.1) (x s.val.2)*K (x t.val.1) (x t.val.2))=
      (if s=t then V else 0)+(if flipOff s=t then V else 0) := by
    have ne : flipOff s ≠ s := fun he => s.property (congrArg (fun t : Off I => t.val.1) he).symm
    by_cases e : s=t
    · subst t;simpa [ne] using diag s
    by_cases e' : flipOff s=t
    · subst t
      rw [if_neg e,if_pos rfl,zero_add]
      change avg (fun x : I → J => K (x s.val.1) (x s.val.2)*K (x s.val.2) (x s.val.1))=V
      exact (avg_congr (fun x : I → J => congrArg (fun z => K (x s.val.1) (x s.val.2)*z) (hs _ _))).trans (diag s)
    · simp only [vanish s t e e',if_neg e,if_neg e',add_zero]
  simp only [sampleQuadratic,pow_two,mix_moment]
  simp_rw [cv]
  simp only [avg_add,avg_at,avg_const,V,pow_two];ring

theorem blend_decomposition {b m : ℕ} [Nonempty (Fin m)] [Nonempty (Off (Fin m))]
    (H : PairTable b) (η : ℝ) (x : Fin m → Fin (b+1)) :
    blend H η x = jointMean H + η*(crossMean H-jointMean H) +
      sampleLinear (linearTerm H η) x + η*sampleQuadratic (residual H) x := by
  let r (i : Fin m) := projection H (x i)
  have dec (s : Off (Fin m)) : symTest H (x s.val.1) (x s.val.2) =
      crossMean H+r s.val.1+r s.val.2+residual H (x s.val.1) (x s.val.2) := by
    dsimp [r,OMA.S_mo_58663.residual];ring
  have pair : avg (fun s : Off (Fin m) => symTest H (x s.val.1) (x s.val.2)) =
      crossMean H+2*avg r+sampleQuadratic (residual H) x := by
    calc
      _ = _ := avg_congr dec
      _ = _ := by rw [avg_add,avg_add,avg_add,avg_const,off_left r,off_right r];unfold sampleQuadratic;ring
  change (1-η)*avg (fun i => H (x i) (x i))+η*avg (fun s : Off (Fin m) => symTest H (x s.val.1) (x s.val.2))=_
  rw [pair]
  simp only [sampleLinear,linearTerm,avg_add,avg_mul,avg_sub,avg_const]
  dsimp only [r];ring

theorem blend_risk {b m : ℕ} (hm : 2 ≤ m) (H : PairTable b) (η : ℝ) :
    avg (fun x : Fin m → Fin (b+1) => blend H η x)=jointMean H+η*(crossMean H-jointMean H) ∧
    avg (fun x : Fin m → Fin (b+1) => (blend H η x-jointMean H)^2)=
        (η*(crossMean H-jointMean H))^2+avg (fun i => (linearTerm H η i)^2)/(m:ℝ)+
        2*η^2*avg (fun i => avg (fun j => (residual H i j)^2))/((m:ℝ)*((m:ℝ)-1)) := by
  let _ : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
  let _ : Nonempty (Off (Fin m)) := ⟨⟨(⟨0,by omega⟩,⟨1,by omega⟩),fun h => Nat.zero_ne_one (congrArg Fin.val h)⟩⟩
  let δ := η*(crossMean H-jointMean H)
  let L : (Fin m → Fin (b+1)) → ℝ := sampleLinear (linearTerm H η)
  let Q : (Fin m → Fin (b+1)) → ℝ := sampleQuadratic (residual H)
  obtain ⟨lz,lv⟩ := linear_moments (I := Fin m) _ (linear_zero H η)
  have qz := off_mean (I := Fin m) _ (residual_zero H)
  have qv := quadratic_moments (I := Fin m) _ (residual_zero H) (residual_swap H)
  have mixed := mixed_orthogonal (I := Fin m) _ (residual_zero H) (residual_swap H) (linearTerm H η)
  change avg L=0 at lz
  change avg Q=0 at qz
  change avg (fun x => (L x)^2)=_ at lv
  change avg (fun x => (Q x)^2)=_ at qv
  change avg (fun x => Q x*L x)=0 at mixed
  rw [Fintype.card_fin] at lv
  rw [off_card] at qv
  constructor
  · calc
      _ = avg (fun x => jointMean H+δ+L x+η*Q x) := avg_congr (blend_decomposition H η)
      _ = _ := by simp only [avg_add,avg_mul,avg_const,lz,qz,mul_zero,add_zero];rfl
  · have expansion (x : Fin m → Fin (b+1)) : (blend H η x-jointMean H)^2 =
        δ^2 + (2*δ)*L x + (2*δ*η)*Q x + (L x)^2 +
        (2*η)*(Q x*L x) + η^2*(Q x)^2 := by
      rw [blend_decomposition]
      change (jointMean H+δ+L x+η*Q x-jointMean H)^2=_
      ring
    rw [avg_congr expansion]
    simp only [avg_add,avg_mul,avg_const,lz,qz,mixed,mul_zero,add_zero,lv,qv]
    dsimp only [δ];ring

end SparseCubature

theorem OMA.solution : type_of% @OMA.S_mo_58663.main := by
  refine ⟨?_,SparseCubature.compress,?_,fun _ hm H a => SparseCubature.pairing_error hm H a,
    fun _ _ hm H η => SparseCubature.blend_risk hm H η⟩
  · intros
    simp
  · intro d n φ T h x a
    simpa only [SparseCubature.unbiased_symmetrization φ T h x] using
      SparseCubature.variance_identity (fun p : Equiv.Perm (Fin (n+1)) => T (x ∘ p)) a
