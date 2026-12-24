import OMAStatements.S_mo_387233
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_387233

namespace OMA.X311w3b

theorem rmod_zero_of_self_add {R M : Type} {rR : CRing R} (m : RMod rR M) (x : M)
    (h : m.add x x = x) : x = m.zero := by
  have := congrArg (m.add (m.neg x)) h
  rw [← m.add_assoc, m.add_left_neg, m.zero_add] at this
  exact this

abbrev acgOf {R M : Type} {rR : CRing R} (m : RMod rR M) : AddCommGroup M where
  add := m.add
  zero := m.zero
  neg := m.neg
  add_assoc := m.add_assoc
  zero_add := m.zero_add
  add_zero := m.add_zero
  nsmul := fun k x => @nsmulRec M ⟨m.zero⟩ ⟨m.add⟩ k x
  zsmul := fun k x => @zsmulRec M ⟨m.zero⟩ ⟨m.add⟩ ⟨m.neg⟩ (fun k x => @nsmulRec M ⟨m.zero⟩ ⟨m.add⟩ k x) k x
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  neg_add_cancel := m.add_left_neg
  add_comm := m.add_comm

abbrev ringOf {R A : Type} {rR : CRing R} (dA : DGAlg rR A) : Ring A :=
  { acgOf dA.mod with
    mul := dA.mul
    one := dA.one
    mul_assoc := dA.mul_assoc
    one_mul := dA.one_mul
    mul_one := dA.mul_one
    left_distrib := dA.left_distrib
    right_distrib := dA.right_distrib
    zero_mul := fun a => rmod_zero_of_self_add dA.mod (dA.mul dA.mod.zero a)
      (by rw [← dA.right_distrib, dA.mod.add_zero])
    mul_zero := fun a => rmod_zero_of_self_add dA.mod (dA.mul a dA.mod.zero)
      (by rw [← dA.left_distrib, dA.mod.add_zero]) }

theorem finSum_eq {R A : Type} {rR : CRing R} (dA : DGAlg rR A) :
    ∀ {n : Nat} (f : Fin n → A), finSum dA.mod f =
      @Finset.sum (Fin n) A (@AddCommGroup.toAddCommMonoid A (@Ring.toAddCommGroup A (ringOf dA)))
        Finset.univ f
  | 0, f => by
    let _ : Ring A := ringOf dA
    show dA.mod.zero = _
    rw [Finset.univ_eq_empty, Finset.sum_empty]; rfl
  | n + 1, f => by
    let _ : Ring A := ringOf dA
    rw [Fin.sum_univ_succ, ← finSum_eq]; rfl

def sg {A : Type} [Neg A] (b : Bool) (x : A) : A := if b then -x else x

def aNab {A : Type} [Ring A] {n : Nat} (P d : A → A) (Ω : Fin n → Fin n → A)
    (v : Fin n → A) : Fin n → A :=
  fun i => d (v i) + ∑ j, P (v j) * Ω i j

def aCurv {A : Type} [Ring A] {n : Nat} (P d : A → A) (Ω : Fin n → Fin n → A)
    (i j : Fin n) : A :=
  d (Ω i j) + ∑ k, P (Ω k j) * Ω i k

def aPar {A : Type} [Ring A] {n : Nat} (σ : Fin n → Bool) (P : A → A) (v : Fin n → A) :
    Fin n → A :=
  fun i => sg (σ i) (P (v i))

def aVM {A : Type} [Ring A] {n : Nat} (v : Fin n → A) (g : Fin n → Fin n → A) : Fin n → A :=
  fun i => ∑ j, v j * g j i

theorem nabla_eq {R A : Type} {rR : CRing R} (dA : DGAlg rR A) {n : Nat} {σ : Fin n → Bool}
    (Ω : SuperConn dA n σ) (v : Fin n → A) :
    nabla dA Ω v = @aNab A (ringOf dA) n dA.parity dA.d Ω.entry v := by
  funext i; simp only [nabla, finSum_eq]; rfl

theorem mcCurv_eq {R A : Type} {rR : CRing R} (dA : DGAlg rR A) {n : Nat} {σ : Fin n → Bool}
    (Ω : SuperConn dA n σ) (i j : Fin n) :
    mcCurv dA Ω i j = @aCurv A (ringOf dA) n dA.parity dA.d Ω.entry i j := by
  simp only [mcCurv, finSum_eq]; rfl

theorem vm_eq {R A : Type} {rR : CRing R} (dA : DGAlg rR A) {n : Nat}
    (v : Fin n → A) (g : Fin n → Fin n → A) :
    vecMatMul dA v g = @aVM A (ringOf dA) n v g := by
  funext i; simp only [vecMatMul, finSum_eq]; rfl

section abstr
variable {A : Type} [Ring A]

theorem addmap_sum {B : Type} [AddCommGroup B] (f : A → B) (hf : ∀ a b, f (a + b) = f a + f b)
    {ι : Type} (s : Finset ι) (g : ι → A) : f (∑ i ∈ s, g i) = ∑ i ∈ s, f (g i) :=
  map_sum (AddMonoidHom.mk' f hf) g s

theorem addmap_neg {B : Type} [AddCommGroup B] (f : A → B) (hf : ∀ a b, f (a + b) = f a + f b)
    (a : A) : f (-a) = -f a :=
  map_neg (AddMonoidHom.mk' f hf) a

theorem addmap_zero {B : Type} [AddCommGroup B] (f : A → B)
    (hf : ∀ a b, f (a + b) = f a + f b) : f 0 = 0 :=
  map_zero (AddMonoidHom.mk' f hf)

theorem sg_add (b : Bool) (x y : A) : sg b (x + y) = sg b x + sg b y := by
  cases b
  · rfl
  · exact neg_add x y

theorem sg_neg (b : Bool) (x : A) : sg b (-x) = -(sg b x) := by
  cases b <;> simp [sg]

theorem sg_mul (b : Bool) (x y : A) : sg b x * y = sg b (x * y) := by
  cases b <;> simp [sg]

theorem mul_sg (b : Bool) (x y : A) : x * sg b y = sg b (x * y) := by
  cases b <;> simp [sg]

theorem sg_sum (b : Bool) {ι : Type} (s : Finset ι) (f : ι → A) :
    sg b (∑ j ∈ s, f j) = ∑ j ∈ s, sg b (f j) := by
  cases b <;> simp [sg, Finset.sum_neg_distrib]

theorem map_sg (f : A → A) (hf : ∀ a b, f (a + b) = f a + f b) (b : Bool) (x : A) :
    f (sg b x) = sg b (f x) := by
  cases b
  · rfl
  · exact addmap_neg f hf x

theorem sg_sg (b : Bool) (x : A) : sg b (sg b x) = x := by
  cases b <;> simp [sg]

theorem sg_sg_odd (b c : Bool) (x : A) : sg b (sg (!(xor b c)) x) = -(sg c x) := by
  cases b <;> cases c <;> simp [sg]

theorem sg_sg_even (b c : Bool) (x : A) : sg b (sg (xor c b) x) = sg c x := by
  cases b <;> cases c <;> simp [sg]

variable {n : Nat}

theorem aLeib (P d : A → A) (hPm : ∀ a b, P (a * b) = P a * P b)
    (hdm : ∀ a b, d (a * b) = d a * b + P a * d b) (Ω : Fin n → Fin n → A) (a : A)
    (v : Fin n → A) :
    aNab P d Ω (fun i => a * v i) = fun i => d a * v i + P a * aNab P d Ω v i := by
  funext i; simp only [aNab, hdm, hPm, mul_add, Finset.mul_sum, mul_assoc]; abel

theorem aParNab (σ : Fin n → Bool) (P d : A → A) (hPa : ∀ a b, P (a + b) = P a + P b)
    (hPm : ∀ a b, P (a * b) = P a * P b) (hPi : ∀ a, P (P a) = a)
    (hda : ∀ a b, d (a + b) = d a + d b) (hdP : ∀ a, P (d a) = -d (P a))
    (Ω : Fin n → Fin n → A)
    (hΩ : ∀ i j, P (Ω i j) = sg (!(xor (σ i) (σ j))) (Ω i j)) (v : Fin n → A) :
    aPar σ P (aNab P d Ω v) = -(aNab P d Ω (aPar σ P v)) := by
  funext i
  simp only [aPar, aNab, Pi.neg_apply, hPa, addmap_sum P hPa, hPm, hPi, hΩ, hdP,
    map_sg P hPa, map_sg d hda, sg_add, sg_sum, sg_neg, mul_sg, sg_mul, sg_sg_odd, neg_add,
    Finset.sum_neg_distrib]

theorem aNabSq (P d : A → A) (hPa : ∀ a b, P (a + b) = P a + P b)
    (hPm : ∀ a b, P (a * b) = P a * P b) (hPi : ∀ a, P (P a) = a)
    (hda : ∀ a b, d (a + b) = d a + d b) (hdd : ∀ a, d (d a) = 0)
    (hdP : ∀ a, P (d a) = -d (P a))
    (hdm : ∀ a b, d (a * b) = d a * b + P a * d b) (Ω : Fin n → Fin n → A) (v : Fin n → A) :
    aNab P d Ω (aNab P d Ω v) = fun i => ∑ j, v j * aCurv P d Ω i j := by
  funext i
  simp only [aNab, aCurv, hda, hdd, addmap_sum d hda, hdm, hPa, addmap_sum P hPa, hPm, hPi,
    hdP, add_mul, Finset.sum_mul, Finset.sum_add_distrib, mul_add, Finset.mul_sum, neg_mul,
    Finset.sum_neg_distrib, mul_assoc, zero_add]
  have hs : ∑ j, ∑ k, v k * (P (Ω j k) * Ω i j) = ∑ j, ∑ k, v j * (P (Ω k j) * Ω i k) :=
    Finset.sum_comm
  rw [hs]; abel

theorem aFlat_iff (P d : A → A) (hPa : ∀ a b, P (a + b) = P a + P b)
    (hPm : ∀ a b, P (a * b) = P a * P b) (hPi : ∀ a, P (P a) = a)
    (hda : ∀ a b, d (a + b) = d a + d b) (hdd : ∀ a, d (d a) = 0)
    (hdP : ∀ a, P (d a) = -d (P a))
    (hdm : ∀ a b, d (a * b) = d a * b + P a * d b) (Ω : Fin n → Fin n → A) :
    (∀ v, aNab P d Ω (aNab P d Ω v) = 0) ↔ ∀ i j, aCurv P d Ω i j = 0 := by
  constructor
  · intro h i j
    have := congrFun (h (fun k => if k = j then 1 else 0)) i
    rw [aNabSq P d hPa hPm hPi hda hdd hdP hdm] at this
    simpa using this
  · intro h v
    rw [aNabSq P d hPa hPm hPi hda hdd hdP hdm]
    funext i; simp [h]

theorem aPar_add (σ : Fin n → Bool) (P : A → A) (hPa : ∀ a b, P (a + b) = P a + P b)
    (u v : Fin n → A) : aPar σ P (u + v) = aPar σ P u + aPar σ P v := by
  funext i; simp only [aPar, Pi.add_apply, hPa, sg_add]

theorem aPar_S (σ : Fin n → Bool) (P : A → A) (S : A → A) (hS : ∀ a b, S (a + b) = S a + S b)
    (hPS : ∀ a, P (S a) = S (P a)) (m : Fin n → A) :
    aPar σ P (fun i => S (m i)) = fun i => S (aPar σ P m i) := by
  funext i; simp only [aPar, hPS, map_sg S hS]

theorem aPar_invol (σ : Fin n → Bool) (P : A → A) (hPa : ∀ a b, P (a + b) = P a + P b)
    (hPi : ∀ a, P (P a) = a) (m : Fin n → A) : aPar σ P (aPar σ P m) = m := by
  funext i; simp only [aPar, map_sg P hPa, hPi, sg_sg]

theorem aPar_act (σ : Fin n → Bool) (P : A → A) (hPm : ∀ a b, P (a * b) = P a * P b)
    (a : A) (m : Fin n → A) :
    aPar σ P (fun i => a * m i) = fun i => P a * aPar σ P m i := by
  funext i; simp only [aPar, hPm, mul_sg]

theorem aNab_add (P d : A → A) (hPa : ∀ a b, P (a + b) = P a + P b)
    (hda : ∀ a b, d (a + b) = d a + d b) (Ω : Fin n → Fin n → A) (u v : Fin n → A) :
    aNab P d Ω (u + v) = aNab P d Ω u + aNab P d Ω v := by
  funext i; simp only [aNab, Pi.add_apply, hda, hPa, add_mul, Finset.sum_add_distrib]; abel

theorem aNab_S (P d : A → A) (S : A → A) (hS : ∀ a b, S (a + b) = S a + S b)
    (hPS : ∀ a, P (S a) = S (P a)) (hdS : ∀ a, d (S a) = S (d a))
    (hSm : ∀ a b, S a * b = S (a * b)) (Ω : Fin n → Fin n → A) (m : Fin n → A) :
    aNab P d Ω (fun i => S (m i)) = fun i => S (aNab P d Ω m i) := by
  funext i; simp only [aNab, hdS, hPS, hSm, hS, addmap_sum S hS]

theorem aPushCurv {B : Type} [Ring B] (PA dA' : A → A) (PB dB' : B → B) (φ : A → B)
    (hφa : ∀ a b, φ (a + b) = φ a + φ b) (hφm : ∀ a b, φ (a * b) = φ a * φ b)
    (hφP : ∀ a, φ (PA a) = PB (φ a)) (hφd : ∀ a, φ (dA' a) = dB' (φ a))
    (Ω : Fin n → Fin n → A) (i j : Fin n) :
    aCurv PB dB' (fun i j => φ (Ω i j)) i j = φ (aCurv PA dA' Ω i j) := by
  simp only [aCurv, hφa, addmap_sum φ hφa, hφm, hφP, hφd]

theorem aPushNab {B : Type} [Ring B] (PA dA' : A → A) (PB dB' : B → B) (φ : A → B)
    (hφa : ∀ a b, φ (a + b) = φ a + φ b) (hφm : ∀ a b, φ (a * b) = φ a * φ b)
    (hφP : ∀ a, φ (PA a) = PB (φ a)) (hφd : ∀ a, φ (dA' a) = dB' (φ a))
    (Ω : Fin n → Fin n → A) (v : Fin n → A) (i : Fin n) :
    aNab PB dB' (fun i j => φ (Ω i j)) (fun j => φ (v j)) i = φ (aNab PA dA' Ω v i) := by
  simp only [aNab, hφa, addmap_sum φ hφa, hφm, hφP, hφd]

theorem aVM_add (u v : Fin n → A) (g : Fin n → Fin n → A) :
    aVM (u + v) g = aVM u g + aVM v g := by
  funext i; simp only [aVM, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem aVM_S (S : A → A) (hS : ∀ a b, S (a + b) = S a + S b)
    (hSm : ∀ a b, S a * b = S (a * b)) (v : Fin n → A) (g : Fin n → Fin n → A) :
    aVM (fun j => S (v j)) g = fun i => S (aVM v g i) := by
  funext i; simp only [aVM, hSm, addmap_sum S hS]

theorem aVM_act (a : A) (v : Fin n → A) (g : Fin n → Fin n → A) :
    aVM (fun j => a * v j) g = fun i => a * aVM v g i := by
  funext i; simp only [aVM, Finset.mul_sum, mul_assoc]

theorem aVM_par (σ : Fin n → Bool) (P : A → A) (hPa : ∀ a b, P (a + b) = P a + P b)
    (hPm : ∀ a b, P (a * b) = P a * P b) (g : Fin n → Fin n → A)
    (hg : ∀ i j, P (g i j) = sg (xor (σ i) (σ j)) (g i j)) (v : Fin n → A) :
    aPar σ P (aVM v g) = aVM (aPar σ P v) g := by
  funext i; simp only [aPar, aVM, addmap_sum P hPa, hPm, hg, sg_sum, mul_sg, sg_mul, sg_sg_even]

theorem aVM_nab (P d : A → A) (hPa : ∀ a b, P (a + b) = P a + P b)
    (hPm : ∀ a b, P (a * b) = P a * P b) (hda : ∀ a b, d (a + b) = d a + d b)
    (hdm : ∀ a b, d (a * b) = d a * b + P a * d b) (Ω1 Ω2 g : Fin n → Fin n → A)
    (hgauge : ∀ j i, d (g j i) + ∑ k, P (g j k) * Ω2 i k = ∑ k, Ω1 k j * g k i)
    (v : Fin n → A) :
    aNab P d Ω2 (aVM v g) = aVM (aNab P d Ω1 v) g := by
  funext i
  simp only [aNab, aVM, addmap_sum d hda, hdm, addmap_sum P hPa, hPm, add_mul,
    Finset.sum_mul, Finset.sum_add_distrib, mul_assoc]
  have h1 : ∑ k, ∑ j, P (v j) * (P (g j k) * Ω2 i k) =
      ∑ j, ∑ k, P (v j) * (P (g j k) * Ω2 i k) := Finset.sum_comm
  have h2 : ∑ j, ∑ k, P (v k) * (Ω1 j k * g j i) =
      ∑ j, ∑ k, P (v j) * (Ω1 k j * g k i) := Finset.sum_comm
  have h3 : ∀ j, P (v j) * d (g j i) + ∑ k, P (v j) * (P (g j k) * Ω2 i k) =
      ∑ k, P (v j) * (Ω1 k j * g k i) := by
    intro j
    rw [← Finset.mul_sum, ← mul_add, hgauge, Finset.mul_sum]
  rw [h1, h2, ← Finset.sum_congr rfl (fun j _ => h3 j), Finset.sum_add_distrib]
  abel

theorem aVM_inv (g h : Fin n → Fin n → A)
    (hgh : ∀ i j, ∑ k, g i k * h k j = if i.val = j.val then 1 else 0) (v : Fin n → A) :
    aVM (aVM v g) h = v := by
  funext i
  simp only [aVM, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hgh, Fin.val_inj, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

end abstr

def invHom {R A M N : Type} {rR : CRing R} {dA : DGAlg rR A} {dM : DGMod dA M}
    {dN : DGMod dA N} (Φ : DGModHom dM dN) (ψ : N → M) (h1 : ∀ v, ψ (Φ.toFun v) = v)
    (h2 : ∀ w, Φ.toFun (ψ w) = w) : DGModHom dN dM where
  toFun := ψ
  map_add := fun w1 w2 => by
    calc ψ (dN.mod.add w1 w2) = ψ (dN.mod.add (Φ.toFun (ψ w1)) (Φ.toFun (ψ w2))) := by
          rw [h2, h2]
      _ = ψ (Φ.toFun (dM.mod.add (ψ w1) (ψ w2))) := by rw [Φ.map_add]
      _ = _ := h1 _
  map_smul := fun r w => by
    calc ψ (dN.mod.smul r w) = ψ (dN.mod.smul r (Φ.toFun (ψ w))) := by rw [h2]
      _ = ψ (Φ.toFun (dM.mod.smul r (ψ w))) := by rw [Φ.map_smul]
      _ = _ := h1 _
  map_act := fun a w => by
    calc ψ (dN.act a w) = ψ (dN.act a (Φ.toFun (ψ w))) := by rw [h2]
      _ = ψ (Φ.toFun (dM.act a (ψ w))) := by rw [Φ.map_act]
      _ = _ := h1 _
  map_parity := fun w => by
    calc ψ (dN.parity w) = ψ (dN.parity (Φ.toFun (ψ w))) := by rw [h2]
      _ = ψ (Φ.toFun (dM.parity (ψ w))) := by rw [Φ.map_parity]
      _ = _ := h1 _
  map_diff := fun w => by
    calc ψ (dN.diff w) = ψ (dN.diff (Φ.toFun (ψ w))) := by rw [h2]
      _ = ψ (Φ.toFun (dM.diff (ψ w))) := by rw [Φ.map_diff]
      _ = _ := h1 _

end OMA.X311w3b

open OMA.X311w3b in
theorem OMA.solution : type_of% @OMA.S_mo_387233.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R rR Γ
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro F x v; rfl
    · intro F x u
      rcases u with ⟨⟨x', v⟩, h⟩
      dsimp only [straighten1, grothendieck1] at h
      subst h; rfl
    · intro E e; rfl
    · intro E u
      rcases u with ⟨x, ⟨e, he⟩⟩
      subst he; rfl
    · intros; rfl
    · intros; rfl
    · intros; rfl
    · intros; rfl
  · intro R A rR dA n σ Ω
    let _ : Ring A := ringOf dA
    have hPa : ∀ a b : A, dA.parity (a + b) = dA.parity a + dA.parity b := dA.parity_add
    have hPm : ∀ a b : A, dA.parity (a * b) = dA.parity a * dA.parity b := dA.parity_mul
    have hPi : ∀ a : A, dA.parity (dA.parity a) = a := dA.parity_invol
    have hda : ∀ a b : A, dA.d (a + b) = dA.d a + dA.d b := dA.d_add
    have hdd : ∀ a : A, dA.d (dA.d a) = 0 := dA.d_sq
    have hdP : ∀ a : A, dA.parity (dA.d a) = -dA.d (dA.parity a) := dA.d_parity
    have hdm : ∀ a b : A, dA.d (a * b) = dA.d a * b + dA.parity a * dA.d b := dA.d_mul
    have hflat : (∀ v, nabla dA Ω (nabla dA Ω v) = (freeVecMod dA n).zero) ↔ IsFlat dA Ω := by
      simp only [nabla_eq, IsFlat, mcCurv_eq]
      exact aFlat_iff _ _ hPa hPm hPi hda hdd hdP hdm Ω.entry
    refine ⟨?_, ?_, hflat, ?_⟩
    · intro a v; rw [nabla_eq, nabla_eq]; exact aLeib _ _ hPm hdm _ a v
    · intro v; rw [nabla_eq, nabla_eq]; exact aParNab σ _ _ hPa hPm hPi hda hdP _ Ω.odd_entry v
    · intro hf
      have hsq := hflat.mpr hf
      refine ⟨{ mod := freeVecMod dA n
                act := fun a v i => dA.mul a (v i)
                act_one := fun m => funext fun i => dA.one_mul (m i)
                act_mul := fun a b m => funext fun i => dA.mul_assoc a b (m i)
                act_add_left := fun a b m => funext fun i => dA.right_distrib a b (m i)
                act_add_right := fun a m m' => funext fun i => dA.left_distrib a (m i) (m' i)
                act_smul_left := fun r a m => funext fun i => dA.smul_mul r a (m i)
                act_smul_right := fun r a m => funext fun i => dA.mul_smul r a (m i)
                parity := freeParity dA σ
                parity_add := fun m m' => aPar_add σ _ hPa m m'
                parity_smul := fun r m =>
                  aPar_S σ _ (dA.mod.smul r) (dA.mod.smul_add r) (dA.parity_smul r) m
                parity_invol := fun m => aPar_invol σ _ hPa hPi m
                parity_act := fun a m => aPar_act σ _ hPm a m
                diff := nabla dA Ω
                diff_add := fun m m' => by
                  rw [nabla_eq, nabla_eq, nabla_eq]; exact aNab_add _ _ hPa hda _ m m'
                diff_smul := fun r m => by
                  rw [nabla_eq, nabla_eq]
                  exact aNab_S _ _ (dA.mod.smul r) (dA.mod.smul_add r) (dA.parity_smul r)
                    (dA.d_smul r) (dA.smul_mul r) _ m
                diff_parity := fun m => by
                  rw [nabla_eq, nabla_eq]; exact aParNab σ _ _ hPa hPm hPi hda hdP _ Ω.odd_entry m
                diff_act := fun a m => by
                  rw [nabla_eq, nabla_eq]; exact aLeib _ _ hPm hdm _ a m
                diff_sq := hsq }, rfl, fun _ _ _ => rfl, rfl, rfl⟩
  · intro R A B rR dA dB φ n σ Ω
    let _ : Ring A := ringOf dA
    let _ : Ring B := ringOf dB
    have hφa : ∀ a b : A, φ.toFun (a + b) = φ.toFun a + φ.toFun b := φ.map_add
    have hφm : ∀ a b : A, φ.toFun (a * b) = φ.toFun a * φ.toFun b := φ.map_mul
    have hc : ∀ i j, mcCurv dB (pushConn φ Ω) i j = φ.toFun (mcCurv dA Ω i j) := by
      intro i j; rw [mcCurv_eq, mcCurv_eq]
      exact aPushCurv _ _ _ _ _ hφa hφm φ.map_parity φ.map_d Ω.entry i j
    refine ⟨hc, ?_, ?_⟩
    · intro h i j; rw [hc, h i j]; exact addmap_zero _ hφa
    · intro v i; rw [nabla_eq, nabla_eq]
      exact aPushNab _ _ _ _ _ hφa hφm φ.map_parity φ.map_d Ω.entry v i
  · intro R A rR dA n σ g Ω1 Ω2 dM1 dM2 hm1 ha1 hp1 hd1 hm2 ha2 hp2 hd2 hG
    let _ : Ring A := ringOf dA
    have hPa : ∀ a b : A, dA.parity (a + b) = dA.parity a + dA.parity b := dA.parity_add
    have hPm : ∀ a b : A, dA.parity (a * b) = dA.parity a * dA.parity b := dA.parity_mul
    have hda : ∀ a b : A, dA.d (a + b) = dA.d a + dA.d b := dA.d_add
    have hdm : ∀ a b : A, dA.d (a * b) = dA.d a * b + dA.parity a * dA.d b := dA.d_mul
    have ha1' : dM1.act = fun a v i => dA.mul a (v i) :=
      funext fun a => funext fun v => funext fun i => ha1 a v i
    have ha2' : dM2.act = fun a v i => dA.mul a (v i) :=
      funext fun a => funext fun v => funext fun i => ha2 a v i
    have hG' : ∀ j i, dA.d (g.mat j i) + ∑ k, dA.parity (g.mat j k) * Ω2.entry i k =
        ∑ k, Ω1.entry k j * g.mat k i := by
      intro j i; have := hG j i; simp only [finSum_eq] at this; exact this
    have hinv1 : ∀ v, vecMatMul dA (vecMatMul dA v g.mat) g.invMat = v := by
      intro v; rw [vm_eq, vm_eq]
      exact aVM_inv _ _ (fun i j => by
        have := g.mul_inv i j; simp only [finSum_eq] at this; exact this) v
    have hinv2 : ∀ v, vecMatMul dA (vecMatMul dA v g.invMat) g.mat = v := by
      intro v; rw [vm_eq, vm_eq]
      exact aVM_inv _ _ (fun i j => by
        have := g.inv_mul i j; simp only [finSum_eq] at this; exact this) v
    let Φ : DGModHom dM1 dM2 :=
      { toFun := fun v => vecMatMul dA v g.mat
        map_add := fun m m' => by
          show vecMatMul dA (dM1.mod.add m m') g.mat =
            dM2.mod.add (vecMatMul dA m g.mat) (vecMatMul dA m' g.mat)
          rw [hm1, hm2]; simp only [vm_eq]; exact aVM_add m m' g.mat
        map_smul := fun r m => by
          show vecMatMul dA (dM1.mod.smul r m) g.mat = dM2.mod.smul r (vecMatMul dA m g.mat)
          rw [hm1, hm2]; simp only [vm_eq]
          exact aVM_S (dA.mod.smul r) (dA.mod.smul_add r) (dA.smul_mul r) m g.mat
        map_act := fun a m => by
          show vecMatMul dA (dM1.act a m) g.mat = dM2.act a (vecMatMul dA m g.mat)
          rw [ha1', ha2']; simp only [vm_eq]; exact aVM_act a m g.mat
        map_parity := fun m => by
          show vecMatMul dA (dM1.parity m) g.mat = dM2.parity (vecMatMul dA m g.mat)
          rw [hp1, hp2]; simp only [vm_eq]
          exact (aVM_par σ _ hPa hPm g.mat g.even_mat m).symm
        map_diff := fun m => by
          show vecMatMul dA (dM1.diff m) g.mat = dM2.diff (vecMatMul dA m g.mat)
          rw [hd1, hd2]; simp only [vm_eq, nabla_eq]
          exact (aVM_nab _ _ hPa hPm hda hdm Ω1.entry Ω2.entry g.mat hG' m).symm }
    exact ⟨Φ, invHom Φ (fun w => vecMatMul dA w g.invMat) hinv1 hinv2, fun v => rfl, hinv1, hinv2⟩
  · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
    · intro h
      have := congrArg
        (fun e : (grothendieck1 unipotentLocalSys).Total => (show Int × Int from e.2).1) h
      simp at this
    · intro n Ω i j
      have h' : Ω.entry i j = (-(Ω.entry i j).1, -(Ω.entry i j).2) := Ω.odd_entry i j
      have e1 : (Ω.entry i j).1 = -(Ω.entry i j).1 := congrArg Prod.fst h'
      have e2 : (Ω.entry i j).2 = -(Ω.entry i j).2 := congrArg Prod.snd h'
      refine Prod.ext ?_ ?_ <;> dsimp only <;> omega
    · intro i j; fin_cases i <;> fin_cases j <;> rfl
    · intro i j; fin_cases i <;> fin_cases j <;> rfl
    · intro dM0 dM1 h0 hd0 h1 hd1 f ⟨v, hv⟩
      have hmap := f.map_diff v
      rw [hd0, hd1, hv] at hmap
      have hz : nabla s2DGAlg s2ZeroConn v = fun _ => ((0 : Int), (0 : Int)) := by
        funext i
        apply Prod.ext <;> simp [nabla, finSum, s2DGAlg, s2ZeroConn, int2Mod]
      rw [hz] at hmap
      have hadd := f.map_add (fun _ => ((0 : Int), (0 : Int))) (fun _ => ((0 : Int), (0 : Int)))
      rw [h0, h1] at hadd
      have e1 : (f.toFun (fun _ => ((0 : Int), (0 : Int))) 0).2 =
          (f.toFun (fun _ => ((0 : Int), (0 : Int))) 0).2 +
            (f.toFun (fun _ => ((0 : Int), (0 : Int))) 0).2 :=
        congrArg (fun u => (u 0).2) hadd
      have e2 : (f.toFun (fun _ => ((0 : Int), (0 : Int))) 0).2 = 1 := by
        rw [hmap]; rfl
      omega
