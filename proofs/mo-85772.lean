import OMAStatements.S_mo_85772
import Mathlib

open OMA.S_mo_85772
namespace Chains

variable {G k : Type} {n m : ℕ}

section
variable [CommRing k] {A : (G → k) → Prop}
  {F H : (Fin n → G) → k}

lemma az (A : (G → k) → Prop) (n : ℕ) :
    IsAlgTensor A n (fun _ => 0) := ⟨[], by simp, rfl⟩

lemma apure {f : Fin n → G → k} (h : ∀ i, A (f i)) :
    IsAlgTensor A n (pureTensor f) := by
  refine ⟨[(1,f)], by simpa using h, ?_⟩
  funext x
  simp [evalTensorList]

lemma aadd (h : IsAlgTensor A n F) (l : IsAlgTensor A n H) :
    IsAlgTensor A n (fun x => F x + H x) := by
  obtain ⟨s,hs,rfl⟩ := h
  obtain ⟨t,ht,rfl⟩ := l
  refine ⟨s ++ t, ?_, ?_⟩
  · intro p hp
    exact (List.mem_append.mp hp).elim (hs p) (ht p)
  · funext x
    simp [evalTensorList]

lemma asc (c : k) (h : IsAlgTensor A n F) :
    IsAlgTensor A n (fun x => c * F x) := by
  obtain ⟨s,hs,rfl⟩ := h
  refine ⟨s.map (fun p => (c*p.1,p.2)), ?_, ?_⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact hs q hq
  · funext x
    simp [evalTensorList, List.sum_map_mul_left, Function.comp_def, mul_assoc]

lemma aind {P : ((Fin n → G) → k) → Prop} (h : IsAlgTensor A n F)
    (hz : P (fun _ => 0))
    (ha : ∀ U V, P U → P V → P (fun x => U x + V x))
    (hp : ∀ (c : k) (f : Fin n → G → k), (∀ i, A (f i)) →
      P (fun x => c * pureTensor f x)) : P F := by
  obtain ⟨s,hs,rfl⟩ := h
  induction s with
  | nil => exact hz
  | cons p s ih =>
    exact ha _ (evalTensorList s) (hp p.1 p.2 (hs p (by simp)))
      (ih fun q hq => hs q (List.mem_cons_of_mem _ hq))

lemma amul (hm : ∀ {f g}, A f → A g → A (fun x => f x * g x))
    (h : IsAlgTensor A n F) (l : IsAlgTensor A n H) :
    IsAlgTensor A n (fun x => F x * H x) := by
  refine aind (P := fun U => IsAlgTensor A n (fun x => U x * H x)) h ?_ ?_ ?_
  · simpa using az A n
  · intro _ _ hu hv; simpa only [add_mul] using aadd hu hv
  · intro c f hf
    refine aind (P := fun U => IsAlgTensor A n (fun x => c * pureTensor f x * U x)) l ?_ ?_ ?_
    · simpa using az A n
    · intro _ _ hu hv; simpa only [mul_add] using aadd hu hv
    · intro d g hg
      have t := asc (c*d) (apure (f := fun i x => f i x * g i x)
        (fun i => hm (hf i) (hg i)))
      simpa only [pureTensor, Finset.prod_mul_distrib, mul_mul_mul_comm c d] using t

lemma acon (ho : A (fun _ => 1)) (n : ℕ) (c : k) :
    IsAlgTensor A n (fun _ => c) := by
  simpa [pureTensor] using asc c (apure (f := fun (_ : Fin n) _ => (1 : k)) fun _ => ho)

lemma coord (ho : A (fun _ => 1)) (i : Fin n) {f} (hf : A f) :
    IsAlgTensor A n (fun x => f (x i)) := by
  have t := apure (f := fun j => if j = i then f else fun _ => 1)
    (A := A) (by intro j; split <;> assumption)
  convert t using 1
  funext x
  unfold pureTensor
  rw [Finset.prod_eq_single i] <;> simp_all

lemma asum {ι : Type} (s : Finset ι) (f : ι → (Fin n → G) → k)
    (h : ∀ i, IsAlgTensor A n (f i)) :
    IsAlgTensor A n (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using az A n
  | @insert a s ha ih => simpa [ha] using aadd (h a) ih

variable [Group G] (B : HopfCoordRing G k)

def Reg (n : ℕ) (u : (Fin n → G) → G) :=
  ∀ f, B.mem f → IsAlgTensor B.mem n (fun x => f (u x))

lemma pull {u : (Fin n → G) → Fin m → G} {V : (Fin m → G) → k}
    (hu : ∀ j, Reg B n (fun x => u x j)) (hv : IsAlgTensor B.mem m V) :
    IsAlgTensor B.mem n (fun x => V (u x)) := by
  refine aind (P := fun U => IsAlgTensor B.mem n (fun x => U (u x))) hv ?_ ?_ ?_
  · exact az _ _
  · intro _ _ hs ht; exact aadd hs ht
  · intro c f hf
    apply asc
    unfold pureTensor
    generalize (Finset.univ : Finset (Fin m)) = s
    induction s using Finset.induction_on with
    | empty => simpa using acon B.one_mem n 1
    | @insert i s hi ih =>
      simpa only [Finset.prod_insert hi] using amul B.mul_mem (hu i _ (hf i)) ih

lemma rc (g : G) : Reg B n (fun _ => g) := fun f _ => acon B.one_mem n (f g)

lemma rv (i : Fin n) : Reg B n (fun x => x i) := fun _ h => coord B.one_mem i h

lemma ri {u} (h : Reg B n u) : Reg B n (fun x => (u x)⁻¹) :=
  fun _ hf => h _ (B.antipode_mem hf)

lemma rm {u v} (h : Reg B n u) (l : Reg B n v) :
    Reg B n (fun x => u x * v x) := by
  intro f hf
  apply pull B (u := fun x => ![u x, v x]) _ (B.comul_mem hf)
  intro j
  fin_cases j
  · exact h
  · exact l

lemma slice {V : (Fin (n+1) → G) → k} (h : IsAlgTensor B.mem _ V) (a : G) :
    IsAlgTensor B.mem n (fun x => V (Fin.cons a x)) := by
  apply pull B _ h
  intro j
  cases j using Fin.cases with
  | zero => simpa using (rc B (n := n) a)
  | succ i => simpa using rv B i

end

section
variable [CommRing k]

def D (F : (Fin n → G) → k) (x : Fin (n+1) → G) :=
  ∑ i : Fin (n+1), (-1 : k)^i.val * F (fun j => x (i.succAbove j))

lemma dcons (F : (Fin (n+1) → G) → k) (a : G) (x : Fin (n+1) → G) :
    D F (Fin.cons a x) = F x - D (fun y => F (Fin.cons a y)) x := by
  unfold D
  rw [Fin.sum_univ_succ, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simp only [Fin.succAbove_zero, Fin.cons_succ, Fin.val_zero, pow_zero, one_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have e : (fun j => (Fin.cons a x : Fin (n+2) → G) (i.succ.succAbove j)) =
      Fin.cons a (fun j => x (i.succAbove j)) := by
    funext j
    cases j using Fin.cases with
    | zero => rw [Fin.succAbove_succ_of_le _ _ (Fin.zero_le _)]; simp
    | succ j => simp [Fin.succ_succAbove_succ]
  rw [e]
  simp [pow_succ]

lemma dsub (F H : (Fin n → G) → k) :
    D (fun x => F x - H x) = fun x => D F x - D H x := by
  funext x
  simp [D, mul_sub, Finset.sum_sub_distrib]

lemma dd (F : (Fin n → G) → k) : D (D F) = fun _ => 0 := by
  induction n with
  | zero =>
    funext x
    have e : ∀ y, F y = F (fun _ => x 0) := fun y => congrArg F (Subsingleton.elim _ _)
    simp [D, Fin.sum_univ_two, e]
  | succ n ih =>
    funext x
    obtain ⟨a,y,rfl⟩ : ∃ a y, x = Fin.cons a y :=
      ⟨x 0, Fin.tail x, (Fin.cons_self_tail x).symm⟩
    rw [dcons]
    simp_rw [dcons]
    simp [dsub, ih]

lemma ins (f : Fin (n+1) → G → k) (x : Fin (n+2) → G) :
    dHom (pureTensor f) x =
    ∑ i : Fin (n+2), (-1 : k)^i.val * pureTensor (insertOne i f) x := by
  apply Finset.sum_congr rfl
  intro i _
  unfold pureTensor
  rw [Fin.prod_univ_succAbove (fun j => insertOne i f j (x j)) i]
  simp [insertOne]

variable [Group G] (B : HopfCoordRing G k)

lemma dinv {F : (Fin (n+1) → G) → k} (h : IsGInv F) : IsGInv (dHom F) := by
  intro g x
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (_ * ·) (h g (fun j => x (i.succAbove j)))

lemma da {F : (Fin (n+1) → G) → k} (h : IsAlgTensor B.mem _ F) :
    IsAlgTensor B.mem _ (dHom F) :=
  asum Finset.univ (fun (i : Fin (n+2)) x => (-1 : k)^i.val * F (fun j => x (i.succAbove j)))
    fun i => asc _ (pull B (u := fun x j => x (i.succAbove j)) (fun _ => rv B _) h)

omit [Group G] in
lemma contract {F : (Fin (n+2) → G) → k} (h : dHom F = fun _ => 0) (a : G) :
    dHom (fun y => F (Fin.cons a y)) = F := by
  funext x
  exact (sub_eq_zero.mp ((dcons F a x).symm.trans (congrFun h _))).symm

lemma exactA {F : (Fin (n+2) → G) → k} (h : IsAlgTensor B.mem _ F)
    (e : dHom F = fun _ => 0) :
    ∃ H, IsAlgTensor B.mem (n+1) H ∧ dHom H = F :=
  ⟨_, slice B h 1, contract e 1⟩

end

section
variable [Group G] [CommRing k] (B : HopfCoordRing G k)

lemma pzero (g : Fin n → G) : partialProd g 0 = 1 := by
  cases n <;> simp [partialProd]

lemma pstep (g : Fin n → G) (i : Fin n) :
    partialProd g i.succ = partialProd g i.castSucc * g i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => simp only [partialProd, Fin.cases_succ, Fin.castSucc_zero, Fin.cases_zero, pzero, one_mul, mul_one]
    | succ i =>
      simp only [Fin.castSucc_succ, partialProd, Fin.cases_succ]
      rw [ih, mul_assoc]

lemma pr (j : Fin (n+1)) : Reg B n (fun x => partialProd x j) := by
  induction j using Fin.induction with
  | zero => simpa [pzero] using (rc B (n := n) 1)
  | succ i ih => simpa only [pstep] using rm B ih (rv B i)

lemma homA {F : (Fin (n+1) → G) → k} (h : IsAlgTensor B.mem _ F) :
    IsAlgTensor B.mem _ (homToInh F) :=
  pull B (u := partialProd) (pr B) h

def edges (x : Fin (n+1) → G) (j : Fin n) := (x j.castSucc)⁻¹ * x j.succ

lemma inhA {c : (Fin n → G) → k} (h : IsAlgTensor B.mem _ c) :
    IsGInv (inhToHom c) ∧ IsAlgTensor B.mem _ (inhToHom c) := by
  constructor
  · intro g x
    simp [inhToHom, mul_assoc]
  · exact pull B (u := edges) (fun j => rm B (ri B (rv B j.castSucc)) (rv B j.succ)) h

omit [CommRing k] in
lemma toIn (c : (Fin n → G) → k) : homToInh (inhToHom c) = c := by
  funext g
  simp [homToInh, inhToHom, pstep]

omit [CommRing k] in
lemma toHom {F : (Fin (n+1) → G) → k} (h : IsGInv F) :
    inhToHom (homToInh F) = F := by
  funext x
  have e : partialProd (edges x) = fun j => (x 0)⁻¹ * x j := by
    funext j
    induction j using Fin.induction with
    | zero => simp [pzero]
    | succ i ih => rw [pstep, ih]; simp [edges, mul_assoc]
  exact (congrArg F e).trans (h _ _)

lemma merge (x : Fin (n+2) → G) (j : Fin n) :
    edges (fun i => x (j.succ.castSucc.succAbove i)) = mergeFace j (edges x) := by
  funext i
  simp only [mergeFace, edges]
  split
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega),
        Fin.succAbove_of_castSucc_lt _ _ (by simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega)]
    rfl
  · split
    · have e : i = j := by omega
      subst i
      rw [Fin.succAbove_of_castSucc_lt _ _ (by simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega),
        Fin.succAbove_of_le_castSucc _ _ (by simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ]; omega)]
      simp [Fin.castSucc_succ, mul_assoc]
    · rw [Fin.succAbove_of_le_castSucc _ _ (by simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ]; omega),
        Fin.succAbove_of_le_castSucc _ _ (by simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ]; omega)]
      rfl

lemma chainI (c : (Fin n → G) → k) : inhToHom (dInh c) = dHom (inhToHom c) := by
  funext x
  change dInh c (edges x) = ∑ i : Fin (n+2), (-1 : k)^i.val *
    c (edges (fun m => x (i.succAbove m)))
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  simp only [dInh, merge]
  simp [Fin.succAbove_last, edges, Fin.castSucc_succ]
  rfl

lemma chainH {F : (Fin (n+1) → G) → k} (h : IsGInv F) :
    homToInh (dHom F) = dInh (homToInh F) := by
  conv_rhs => rw [← toIn (dInh _), chainI, toHom h]

omit [CommRing k] in
lemma constInv {F : (Fin 1 → G) → k} (h : IsGInv F) :
    ∃ c : k, F = fun _ => c := by
  refine ⟨F (fun _ => 1), ?_⟩
  funext x
  convert h (x 0) (fun _ => 1) using 2
  funext i
  simp [Subsingleton.elim i (0 : Fin 1)]

lemma hzero (F : (Fin 1 → G) → k) :
    (IsGInv F ∧ IsAlgTensor B.mem 1 F) ↔ (∃ c : k, F = fun _ => c) := by
  refine ⟨fun h => constInv h.1, ?_⟩
  rintro ⟨c,rfl⟩
  exact ⟨fun _ _ => rfl, acon B.one_mem _ _⟩

end

section
variable [Field k] {f g : kˣ → k}

lemma lzero : IsLaurentFn (fun _ : kˣ => (0 : k)) := ⟨[], rfl⟩

lemma lm (a : k) (i : ℤ) : IsLaurentFn (fun x : kˣ => a * (x : k)^i) := by
  exact ⟨[(a,i)], by funext x; simp [evalLaurent]⟩

lemma la (h : IsLaurentFn f) (t : IsLaurentFn g) :
    IsLaurentFn (fun x => f x + g x) := by
  obtain ⟨s,rfl⟩ := h
  obtain ⟨u,rfl⟩ := t
  exact ⟨s ++ u, by funext x; simp [evalLaurent]⟩

lemma lind {P : (kˣ → k) → Prop} (h : IsLaurentFn f)
    (hz : P (fun _ => 0))
    (ha : ∀ u v, P u → P v → P (fun x => u x + v x))
    (hp : ∀ (a : k) (i : ℤ), P (fun x => a * (x : k)^i)) : P f := by
  obtain ⟨s,rfl⟩ := h
  induction s with
  | nil => exact hz
  | cons p s ih => exact ha _ (evalLaurent s) (hp p.1 p.2) ih

lemma ls (a : k) (h : IsLaurentFn f) : IsLaurentFn (fun x => a * f x) := by
  refine lind (P := fun u => IsLaurentFn (fun x => a * u x)) h ?_ ?_ ?_
  · simpa using (lzero (k := k))
  · intro _ _ hu hv; simpa only [mul_add] using la hu hv
  · intro b i; simpa only [mul_assoc] using lm (a*b) i

lemma lp (h : IsLaurentFn f) (t : IsLaurentFn g) : IsLaurentFn (fun x => f x * g x) := by
  refine lind (P := fun u => IsLaurentFn (fun x => u x * g x)) h ?_ ?_ ?_
  · simpa using (lzero (k := k))
  · intro _ _ hu hv; simpa only [add_mul] using la hu hv
  · intro a i
    refine lind (P := fun u => IsLaurentFn (fun x => a * (x : k)^i * u x)) t ?_ ?_ ?_
    · simpa using (lzero (k := k))
    · intro _ _ hu hv; simpa only [mul_add] using la hu hv
    · intro b j
      convert lm (a*b) (i+j) using 1
      funext x
      rw [zpow_add₀ x.ne_zero]
      ring

lemma lo : IsLaurentFn (fun _ : kˣ => (1 : k)) := by simpa using lm (1 : k) 0

def torus (k : Type) [Field k] : HopfCoordRing kˣ k where
  mem := IsLaurentFn
  one_mem := lo
  add_mem := la
  mul_mem := lp
  smul_mem a := ls a
  comul_mem := by
    intro f h
    refine lind (P := fun u => IsAlgTensor IsLaurentFn 2 (fun x => u (x 0 * x 1))) h
      (az _ _) (fun _ _ => aadd) ?_
    intro a i
    have e : IsLaurentFn (fun x : kˣ => (x : k)^i) := by simpa using lm (1 : k) i
    simpa [mul_zpow] using asc a (amul lp (coord lo (0 : Fin 2) e) (coord lo 1 e))
  antipode_mem := by
    intro f h
    refine lind (P := fun u => IsLaurentFn (fun x => u x⁻¹)) h lzero (fun _ _ => la) ?_
    intro a i
    simpa [inv_zpow] using lm a (-i)

lemma haar (k : Type) [Field k] :
    ∃ L : (kˣ → k) →ₗ[k] k, L (fun _ => 1) = 1 ∧
      ∀ f, IsLaurentFn f → ∀ g : kˣ, L (fun a => f (g*a)) = L f := by
  classical
  let b := Module.Basis.span (linearIndependent_monoidHom kˣ k)
  let w : (kˣ →* k) → k := fun χ => if χ = 1 then 1 else 0
  obtain ⟨L,hL⟩ := (b.constr k w).exists_extend
  have he (χ : kˣ →* k) : L χ = w χ := by
    have h := DFunLike.congr_fun hL (b χ)
    rw [Module.Basis.constr_basis] at h
    simpa only [b, Module.Basis.span_apply, LinearMap.comp_apply, Submodule.subtype_apply] using h
  refine ⟨L, ?_, ?_⟩
  · exact (he 1).trans (by simp [w])
  intro f hf g
  refine lind (P := fun u => L (fun a => u (g*a)) = L u) hf rfl ?_ ?_
  · intro u v hu hv
    change L ((fun a => u (g*a)) + (fun a => v (g*a))) = L (u + v)
    rw [map_add, map_add, hu, hv]
  · intro a i
    let χ : kˣ →* k := ⟨⟨fun x => (x : k)^i, by simp⟩, by simp [mul_zpow]⟩
    change L (fun x => a * χ (g*x)) = L (a • (χ : kˣ → k))
    have h : (fun x => a * χ (g*x)) = (a * χ g) • (χ : kˣ → k) := by
      funext x
      simp [mul_assoc]
    rw [h, map_smul, map_smul, he]
    by_cases t : χ = 1 <;> simp [w,t]

end

section
variable [Field k] [Group G] (B : HopfCoordRing G k)

lemma splitA {F : (Fin (n+1) → G) → k} (h : IsAlgTensor B.mem _ F)
    (P : (G → (Fin n → G) → k) → Prop)
    (hz : P (fun _ _ => 0))
    (ha : ∀ U V, P U → P V → P (fun a x => U a x + V a x))
    (hp : ∀ f H, B.mem f → IsAlgTensor B.mem n H → P (fun a x => f a * H x)) :
    P (fun a x => F (Fin.cons a x)) := by
  refine aind (P := fun U => P (fun a x => U (Fin.cons a x))) h hz
    (fun _ _ => ha _ _) ?_
  intro c f hf
  have t := hp _ _ (B.smul_mem c (hf 0))
    (apure (f := fun i : Fin n => f i.succ) (fun i => hf i.succ))
  simpa only [pureTensor, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_assoc] using t

lemma avg (L : (G → k) →ₗ[k] k) (ho : L (fun _ => 1) = 1)
    (hl : ∀ f, B.mem f → ∀ g, L (fun a => f (g*a)) = L f)
    {F : (Fin (n+2) → G) → k} (hi : IsGInv F) (ha : IsAlgTensor B.mem _ F)
    (hd : dHom F = fun _ => 0) :
    ∃ H, IsGInv H ∧ IsAlgTensor B.mem (n+1) H ∧ dHom H = F := by
  refine ⟨fun x => L (fun a => F (Fin.cons a x)), ?_, ?_, ?_⟩
  · intro g x
    have mem : B.mem (fun a => F (Fin.cons a x)) := by
      refine splitA B ha (fun U => B.mem (fun a => U a x)) ?_
        (fun _ _ => B.add_mem) ?_
      · simpa using B.smul_mem 0 B.one_mem
      · intro f H hf _
        simpa only [mul_comm (H x)] using B.smul_mem (H x) hf
    refine Eq.trans ?_ (hl _ mem g⁻¹)
    apply congrArg L
    funext a
    refine Eq.trans ?_ (hi g (Fin.cons (g⁻¹*a) x))
    apply congrArg F
    funext i
    cases i using Fin.cases <;> simp
  · refine splitA B ha (fun U => IsAlgTensor B.mem (n+1)
      (fun x => L (fun a => U a x))) ?_ ?_ ?_
    · exact acon B.one_mem _ _
    · intro U V hu hv
      simp only [← Pi.add_def, map_add]
      exact aadd hu hv
    · intro f H _ hH
      have e (x) : (fun a => f a * H x) = H x • f := by funext a; simp [mul_comm]
      simp_rw [e, map_smul, smul_eq_mul, mul_comm _ (L f)]
      exact asc _ hH
  · funext x
    have e : (∑ i : Fin (n+2), (-1 : k)^i.val •
        (fun a => F (Fin.cons a (fun j => x (i.succAbove j))))) =
        F x • (fun _ : G => (1 : k)) := by
      funext a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_one]
      exact congrFun (contract hd a) x
    have t := congrArg L e
    simp only [map_sum, map_smul, ho, smul_eq_mul, mul_one] at t
    exact t

end

section
open Multiplicative
variable [Field k] {f g : Multiplicative k → k}

lemma pc (a : k) : IsPolyFn (fun _ : Multiplicative k => a) :=
  ⟨[a], by funext x; simp [evalPoly]⟩

lemma px : IsPolyFn (fun x : Multiplicative k => x.toAdd) :=
  ⟨[0,1], by funext x; simp [evalPoly]⟩

lemma pa (h : IsPolyFn f) (t : IsPolyFn g) : IsPolyFn (fun x => f x + g x) := by
  obtain ⟨s,rfl⟩ := h
  obtain ⟨u,rfl⟩ := t
  induction s generalizing u with
  | nil => exact ⟨u, by funext x; simp [evalPoly]⟩
  | cons a s ih =>
    cases u with
    | nil => exact ⟨a::s, by funext x; simp [evalPoly]⟩
    | cons b u =>
      obtain ⟨v,hv⟩ := ih u
      refine ⟨(a+b)::v, ?_⟩
      funext x
      simp only [evalPoly, ← hv]
      ring

lemma ps (c : k) (h : IsPolyFn f) : IsPolyFn (fun x => c * f x) := by
  obtain ⟨s,rfl⟩ := h
  induction s with
  | nil => simpa [evalPoly] using pc (0 : k)
  | cons a s ih =>
    obtain ⟨v,hv⟩ := ih
    refine ⟨(c*a)::v, ?_⟩
    funext x
    simp only [evalPoly, ← hv]
    ring

lemma pm (h : IsPolyFn f) (t : IsPolyFn g) : IsPolyFn (fun x => f x * g x) := by
  obtain ⟨s,rfl⟩ := h
  induction s with
  | nil => simpa [evalPoly] using pc (0 : k)
  | cons a s ih =>
    obtain ⟨v,hv⟩ := ih
    have e : IsPolyFn (fun x => x.toAdd * (evalPoly s x * g x)) :=
      ⟨0::v, by funext x; simp [evalPoly, ← hv]⟩
    simpa only [evalPoly, add_mul, mul_assoc] using pa (ps a t) e

def line (k : Type) [Field k] : HopfCoordRing (Multiplicative k) k where
  mem := IsPolyFn
  one_mem := pc 1
  add_mem := pa
  mul_mem := pm
  smul_mem c := ps c
  comul_mem := by
    rintro f ⟨s,rfl⟩
    induction s with
    | nil => exact az _ _
    | cons a s ih =>
      exact aadd (acon (pc 1) _ a) (amul pm
        (aadd (coord (pc 1) 0 px) (coord (pc 1) 1 px)) ih)
  antipode_mem := by
    rintro f ⟨s,rfl⟩
    induction s with
    | nil => exact pc 0
    | cons a s ih =>
      have neg : IsPolyFn (fun x : Multiplicative k => -x.toAdd) := by
        simpa using ps (-1 : k) px
      exact pa (pc a) (pm neg ih)

def step (k : Type) [Field k] : Multiplicative k := ofAdd 1

def falling (k : Type) [Field k] : ℕ → Multiplicative k → k
  | 0, _ => 1
  | n+1, x => falling k n x * (x.toAdd - n)

lemma fallPoly (n : ℕ) : IsPolyFn (falling k n) := by
  induction n with
  | zero => exact pc 1
  | succ n ih => simpa only [sub_eq_add_neg, falling] using pm ih (pa px (pc (-(n : k))))

lemma fallStep (n : ℕ) (x : Multiplicative k) :
    falling k (n+1) (step k * x) - falling k (n+1) x = (n+1 : k) * falling k n x := by
  induction n with
  | zero => simp [falling, step]
  | succ n ih =>
    rw [falling, sub_eq_iff_eq_add.mp ih]
    simp only [falling, step, toAdd_mul, toAdd_ofAdd, Nat.cast_add, Nat.cast_one]
    ring

def HasDiff (f : Multiplicative k → k) :=
  ∃ g, IsPolyFn g ∧ ∀ x, g (step k * x) - g x = f x

lemma hadd (h : HasDiff f) (l : HasDiff g) : HasDiff (fun x => f x + g x) := by
  obtain ⟨u,hu,eu⟩ := h
  obtain ⟨v,hv,ev⟩ := l
  refine ⟨_, pa hu hv, fun x => ?_⟩
  dsimp only
  rw [← eu, ← ev]
  ring

lemma hscale (c : k) (h : HasDiff f) : HasDiff (fun x => c * f x) := by
  obtain ⟨u,hu,eu⟩ := h
  exact ⟨_, ps c hu, fun x => by rw [← mul_sub, eu]⟩

variable [CharZero k]

lemma antidiff (hf : IsPolyFn f) : HasDiff f := by
  suffices ∀ n, HasDiff (fun x => falling k n x * f x) by simpa [falling] using this 0
  obtain ⟨s,rfl⟩ := hf
  induction s with
  | nil =>
    intro n
    exact ⟨_, pc 0, fun x => by simp [evalPoly]⟩
  | cons a s ih =>
    intro n
    have h : HasDiff (falling k n) := by
      refine ⟨_, ps (n+1 : k)⁻¹ (fallPoly (n+1)), fun x => ?_⟩
      rw [← mul_sub, fallStep, inv_mul_cancel_left₀ (by exact_mod_cast Nat.succ_ne_zero n)]
    convert hadd (hscale a h) (hadd (ih (n+1)) (hscale (n : k) (ih n))) using 1
    funext x
    simp only [evalPoly, falling]
    ring

lemma periodic (hf : IsPolyFn f) (h : ∀ x, f (step k * x) = f x) (g : Multiplicative k) :
    f g = f 1 := by
  obtain ⟨s,rfl⟩ := hf
  obtain ⟨p,hp⟩ : ∃ p : Polynomial k, ∀ x : Multiplicative k,
      p.eval x.toAdd = evalPoly s x := by
    clear h
    induction s with
    | nil => exact ⟨0, by simp [evalPoly]⟩
    | cons a s ih =>
      obtain ⟨p,hp⟩ := ih
      exact ⟨Polynomial.C a + Polynomial.X * p, by simp [evalPoly,hp]⟩
  have hn (n : ℕ) : evalPoly s (ofAdd (n : k)) = evalPoly s 1 := by
    induction n with
    | zero => simp
    | succ n ih => simpa [step,mul_comm] using (h (ofAdd (n : k))).trans ih
  have he : p = Polynomial.C (evalPoly s 1) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := k))).mono
    rintro _ ⟨n,rfl⟩
    simp only [Set.mem_ofPred_eq, Polynomial.eval_C]
    exact (hp (ofAdd (n : k))).trans (hn n)
  rw [← hp g, he, Polynomial.eval_C]

end

section
open Multiplicative
variable [Field k] [CharZero k]

def tr (x : Fin n → Multiplicative k) := fun j => step k * x j

def normX (x : Fin (n+1) → Multiplicative k) := fun j => (x 0)⁻¹ * x j

omit [CharZero k] in
lemma orbit {F : (Fin n → Multiplicative k) → k} (h : IsAlgTensor IsPolyFn _ F) :
    IsAlgTensor (line k).mem (n+1) (fun y => F (fun i => y 0 * y i.succ)) :=
  pull (line k) (u := fun y i => y 0 * y i.succ)
    (fun i => rm _ (rv _ 0) (rv _ i.succ)) h

lemma fixed {F : (Fin n → Multiplicative k) → k} (h : IsAlgTensor IsPolyFn _ F)
    (he : ∀ x, F (tr x) = F x) : IsGInv F := by
  intro g x
  have t : IsPolyFn (fun a => F (fun j => a * x j)) := by
    have e := splitA (line k) (orbit h) (fun U => IsPolyFn (fun a => U a x))
      (pc 0) (fun _ _ => pa) (fun f H hf _ => by
        simpa only [mul_comm (H x)] using ps (H x) hf)
    simpa using e
  have e := periodic t (fun a => by
    simp only [mul_assoc]
    exact he (fun j => a * x j)) g
  simpa using e

def Primitive (F : (Fin n → Multiplicative k) → k) :=
  ∃ H, IsAlgTensor IsPolyFn n H ∧ ∀ x, H (tr x) - H x = F x

lemma integrate {F : (Fin (n+1) → Multiplicative k) → k} (h : IsAlgTensor IsPolyFn _ F) :
    Primitive F := by
  have e := orbit h
  suffices Primitive (fun x : Fin (n+1) → Multiplicative k =>
      F (fun i => (Fin.cons (x 0) (normX x) : Fin (n+2) → Multiplicative k) 0 *
        (Fin.cons (x 0) (normX x) : Fin (n+2) → Multiplicative k) i.succ)) by
    simpa [normX] using this
  refine splitA (line k) e (fun U => Primitive (fun x => U (x 0) (normX x))) ?_ ?_ ?_
  · exact ⟨_, az _ _, by simp⟩
  · rintro U V ⟨u,hu,eu⟩ ⟨v,hv,ev⟩
    refine ⟨_, aadd hu hv, fun x => ?_⟩
    dsimp only at *
    rw [← eu x, ← ev x]
    ring
  · intro f H hf hH
    obtain ⟨u,hu,eu⟩ := antidiff hf
    have t : IsAlgTensor (line k).mem (n+1) (fun x => H (normX x)) :=
      pull (line k) (u := normX)
        (fun i => rm _ (ri _ (rv _ 0)) (rv _ i)) hH
    refine ⟨_, amul pm (coord (pc 1) 0 hu) t, fun x => ?_⟩
    have en : normX (tr x) = normX x := by funext i; simp [normX, tr, mul_assoc]
    rw [en, ← sub_mul]
    exact congrArg (· * H (normX x)) (eu (x 0))

def delta (F : (Fin n → Multiplicative k) → k) (x : Fin n → Multiplicative k) :=
  F (tr x) - F x

omit [CharZero k] in
lemma deltaD (F : (Fin (n+1) → Multiplicative k) → k) :
    dHom (delta F) = delta (dHom F) := dsub (fun x => F (tr x)) F

omit [CharZero k] in
lemma minusA {F H : (Fin n → Multiplicative k) → k} (h : IsAlgTensor IsPolyFn _ F)
    (t : IsAlgTensor IsPolyFn _ H) : IsAlgTensor IsPolyFn _ (fun x => F x - H x) := by
  simpa [sub_eq_add_neg] using aadd h (asc (-1) t)

omit [CharZero k] in
lemma deltaA {F : (Fin n → Multiplicative k) → k} (h : IsAlgTensor IsPolyFn _ F) :
    IsAlgTensor IsPolyFn _ (delta F) :=
  minusA (pull (line k) (u := tr) (fun i => rm _ (rc _ _) (rv _ i)) h) h

omit [CharZero k] in
lemma deltaClosed {F : (Fin (n+1) → Multiplicative k) → k} (hi : IsGInv (dHom F)) :
    dHom (delta F) = fun _ => 0 := by
  rw [deltaD]
  funext x
  exact sub_eq_zero.mpr (hi (step k) x)

lemma higher {F : (Fin (n+3) → Multiplicative k) → k} (hi : IsGInv F)
    (ha : IsAlgTensor IsPolyFn _ F) (hd : dHom F = fun _ => 0) :
    ∃ H, IsGInv H ∧ IsAlgTensor IsPolyFn (n+2) H ∧ dHom H = F := by
  obtain ⟨U,hu,rfl⟩ := exactA (line k) ha hd
  obtain ⟨V,hv,ev⟩ := exactA (line k) (deltaA hu) (deltaClosed hi)
  obtain ⟨W,hw,ew⟩ := integrate hv
  have eq : delta W = V := funext ew
  have h := minusA hu (da (line k) hw)
  refine ⟨_, fixed h ?_, h, ?_⟩
  · intro x
    have et := congrFun ((deltaD W).symm.trans ((congrArg dHom eq).trans ev)) x
    unfold delta at et
    linear_combination -et
  · change D (fun x => U x - D W x) = D U
    simp [dsub, dd]
end

section
open Multiplicative
variable [Field k] [CharZero k]

omit [CharZero k] in
lemma dlow (H : (Fin 1 → Multiplicative k) → k) (x : Fin 2 → Multiplicative k) :
    dHom H x = H (fun _ => x 1) - H (fun _ => x 0) := by
  have e (y : Fin 1 → Multiplicative k) : H y = H (fun _ => y 0) :=
    congrArg H (funext fun i => congrArg y (Subsingleton.elim _ _))
  rw [dHom, Fin.sum_univ_two, e (fun j => x ((0 : Fin 2).succAbove j)),
    e (fun j => x ((1 : Fin 2).succAbove j))]
  simp [Fin.succAbove, sub_eq_add_neg]

omit [CharZero k] in
lemma omegaVal : gaCanonicalCocycle ![(1 : Multiplicative k), step k] = 1 := by
  simp [gaCanonicalCocycle, step]

omit [CharZero k] in
lemma canonical (k : Type) [Field k] :
    IsGInv (gaCanonicalCocycle (k := k)) ∧
    IsAlgTensor IsPolyFn 2 (gaCanonicalCocycle (k := k)) ∧
    dHom (gaCanonicalCocycle (k := k)) = (fun _ => 0) ∧
    (¬ ∃ H : (Fin 1 → Multiplicative k) → k,
      IsGInv H ∧ dHom H = gaCanonicalCocycle (k := k)) := by
  refine ⟨?_, minusA (coord (pc 1) 1 px) (coord (pc 1) 0 px), ?_, ?_⟩
  · intro g x
    simp [gaCanonicalCocycle]
  · have e : gaCanonicalCocycle (k := k) =
        dHom (fun x : Fin 1 → Multiplicative k => (x 0).toAdd) := by
      funext x
      rw [dlow]
      rfl
    rw [e]
    exact dd (fun x : Fin 1 → Multiplicative k => (x 0).toAdd)
  · rintro ⟨H,hi,he⟩
    obtain ⟨c,rfl⟩ := constInv hi
    have e := congrFun he ![1,step k]
    rw [dlow, omegaVal] at e
    simp at e

lemma first {F : (Fin 2 → Multiplicative k) → k} (hi : IsGInv F)
    (ha : IsAlgTensor IsPolyFn 2 F) (hd : dHom F = fun _ => 0) :
    ∃! c : k, F = fun x => c * gaCanonicalCocycle x := by
  obtain ⟨U,hu,rfl⟩ := exactA (line k) (n := 0) ha hd
  let c := delta U (fun _ => 1)
  have hc (x : Fin 1 → Multiplicative k) : delta U x = c := by
    have e := congrFun (deltaClosed hi) ![1,x 0]
    rw [dlow] at e
    have ex : (fun _ : Fin 1 => x 0) = x := funext fun i => congrArg x (Subsingleton.elim _ _)
    change delta U (fun _ => x 0) - c = 0 at e
    rw [ex] at e
    exact sub_eq_zero.mp e
  have h := minusA hu (asc c (coord (pc 1) 0 px))
  have inv := fixed h (by
    intro x
    have e := hc x
    unfold delta at e
    change U (tr x) - c * (step k * x 0).toAdd = U x - c * (x 0).toAdd
    rw [toAdd_mul, show (step k).toAdd = 1 from rfl]
    linear_combination e)
  obtain ⟨a,ea⟩ := constInv inv
  have he : dHom U = fun x => c * gaCanonicalCocycle x := by
    funext x
    rw [dlow]
    unfold gaCanonicalCocycle
    have e := congrFun ea (fun _ => x 1)
    have t := congrFun ea (fun _ => x 0)
    dsimp only at e t
    linear_combination e - t
  refine ⟨c, he, ?_⟩
  intro b hb
  have e := congrFun (hb.symm.trans he) ![1,step k]
  simpa only [omegaVal, mul_one] using e

end

end Chains

open Chains

theorem OMA.solution : type_of% @OMA.S_mo_85772.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G k _ _ A n
    exact ⟨fun F => dd F, ins, fun _ => dinv, fun _ => da A, fun _ => exactA A⟩
  · intro G k _ _ A n
    exact ⟨fun _ => homA A, fun _ => inhA A, toIn, fun _ => toHom,
      fun _ => chainH, chainI⟩
  · intro k _ _
    obtain ⟨L,ho,hl⟩ := haar k
    exact ⟨⟨torus k, rfl⟩, hzero (torus k), fun _ _ => avg (torus k) L ho hl⟩
  · intro k _ _
    exact ⟨⟨line k, rfl⟩, hzero (line k), canonical k, fun _ => Chains.first,
      fun _ _ => higher⟩
