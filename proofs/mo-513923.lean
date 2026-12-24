import OMAStatements.S_mo_513923
open Module Algebra LinearMap
namespace OMA_Helpers
noncomputable section
abbrev I (n : ℕ) := Fin (n+1)
abbrev V (n : ℕ) := I n → ℂ
abbrev M (n : ℕ) := Fin 3 → V n
abbrev R := ∀ n : ℕ, Module.End ℂ (M n)
abbrev Op := ∀ n : ℕ, Module.End ℂ (V n)
variable {n : ℕ}

def blk (i j : Fin 3) (a : Op) : R := fun n =>
  (LinearMap.single ℂ _ i) ∘ₗ a n ∘ₗ (LinearMap.proj j)

def oneOp : Op := fun _ => 1
def D : Op := fun _ => LinearMap.pi fun i => (i.val : ℂ) • LinearMap.proj i
def S : Op := fun _ => LinearMap.pi fun i =>
  if h : i.val = 0 then 0 else LinearMap.proj ⟨i.val-1, by omega⟩
def P : Op := fun _ => (LinearMap.single ℂ _ 0) ∘ₗ LinearMap.proj 0
def Q : Op := fun n => (LinearMap.single ℂ _ (Fin.last n)) ∘ₗ LinearMap.proj (Fin.last n)
abbrev ops : Set Op := {oneOp,D,S,P,Q}
def gens : Set R := Set.range (fun i => blk i i oneOp) ∪
  (blk 1 0 '' ops) ∪ (blk 2 1 '' ops)
abbrev A := Algebra.adjoin ℂ gens
lemma bm (i j k l : Fin 3) (a b : Op) :
    blk i j a * blk k l b = if j = k then blk i l (a*b) else 0 := by
  ext n x
  by_cases h : j = k <;> simp [blk, h, Pi.single_apply]
lemma fa : Module.Finite ℂ A := by
  let t := gens ∪ Set.image2 (fun a b => blk 2 0 (a*b)) ops ops
  let U := Submodule.span ℂ (insert (1:R) t)
  have ho : ops.Finite := by simp [ops]
  have ht : t.Finite := (((Set.finite_range _).union (ho.image _)).union (ho.image _)).union
    (ho.image2 _ ho)
  have h1 : (1:R) ∈ U := Submodule.subset_span (by simp)
  have hg : ∀ x ∈ gens, x ∈ U := fun x hx => Submodule.subset_span (.inr (.inl hx))
  have hb : ∀ a ∈ ops, ∀ b ∈ ops, blk 2 0 (a*b) ∈ U :=
    fun a ha b hb => Submodule.subset_span (.inr (.inr ⟨a,ha,b,hb,rfl⟩))
  have hc : ∀ x ∈ gens, ∀ y ∈ U, x*y ∈ U := by
    intro x hx y hy
    induction hy using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ h k => rw [mul_add]; exact U.add_mem h k
    | smul c _ _ h => rw [mul_smul_comm]; exact U.smul_mem c h
    | mem y hy =>
      rcases hy with rfl | hy
      · simpa using hg x hx
      have hy' : y ∈ U := Submodule.subset_span (.inr hy)
      have hx' := hg x hx
      have e : oneOp = 1 := rfl
      rcases hx with ((⟨i,rfl⟩ | ⟨a,ha,rfl⟩) | ⟨a,ha,rfl⟩) <;>
        rcases hy with (((⟨j,rfl⟩ | ⟨b,hb',rfl⟩) | ⟨b,hb',rfl⟩) | ⟨b,hb',c,hc,rfl⟩) <;>
        rw [bm] <;> split <;> simp_all only [e, one_mul, mul_one, Submodule.zero_mem] <;>
        first | subst_vars; assumption | exact hb _ ha _ hb' | contradiction
  have sub : A.toSubmodule ≤ U := by
    intro x hx
    have H : ∀ y ∈ U, x*y ∈ U := by
      change x ∈ Algebra.adjoin ℂ gens at hx
      induction hx using Algebra.adjoin_induction with
      | mem x hx => exact hc x hx
      | algebraMap c => intro y hy; rw [← Algebra.smul_def]; exact U.smul_mem c hy
      | add x z _ _ h k => intro y hy; rw [add_mul]; exact U.add_mem (h y hy) (k y hy)
      | mul x z _ _ h k => intro y hy; rw [mul_assoc]; exact h _ (k y hy)
    simpa using H 1 h1
  let : Module.Finite ℂ U := Module.Finite.iff_fg.mpr (Submodule.fg_span (ht.insert _))
  let : IsNoetherian ℂ U := isNoetherian_of_fg_of_noetherian _ (Submodule.fg_span (ht.insert _))
  change Module.Finite ℂ A.toSubmodule
  exact Module.Finite.of_injective (Submodule.inclusion sub) (Submodule.inclusion_injective sub)

instance (priority := high) modM (n : ℕ) : Module A (M n) :=
  Module.compHom _ ((Pi.evalRingHom _ n).comp A.val.toRingHom)
instance (priority := high) sm (n : ℕ) : SMul A (M n) := (modM n).toSMul
instance (priority := high) ma (n : ℕ) : MulAction A (M n) := (modM n).toMulAction
instance (priority := high) da (n : ℕ) : DistribMulAction A (M n) := (modM n).toDistribMulAction
instance (priority := high) dm (n : ℕ) : DistribSMul A (M n) := (da n).toDistribSMul
instance (priority := high) sz (n : ℕ) : SMulZeroClass A (M n) := (dm n).toSMulZeroClass
lemma act (a : A) (x : M n) : a • x = a.val n x := rfl
instance tower (n : ℕ) : IsScalarTower ℂ A (M n) :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

def e (i : Fin 3) : A := ⟨blk i i oneOp, subset_adjoin (.inl (.inl ⟨i,rfl⟩))⟩
def L (a : Op) (h : a ∈ ops := by simp [ops]) : A :=
  ⟨blk 1 0 a, subset_adjoin (.inl (.inr ⟨a,h,rfl⟩))⟩
def B (a : Op) (h : a ∈ ops := by simp [ops]) : A :=
  ⟨blk 2 1 a, subset_adjoin (.inr ⟨a,h,rfl⟩)⟩
abbrev J := L oneOp
abbrev K := B oneOp
def v (i : I n) : V n := Pi.single i 1
def u (r : Fin 3) (i : I n) : M n := Pi.single r (v i)
lemma DJ (a : Op) (h : a ∈ ops) : B a h * J = K * L a h := by
  apply Subtype.ext
  change blk 2 1 a * blk 1 0 1 = blk 2 1 1 * blk 1 0 a
  simp [bm]
lemma ds : B D * L S = B S * L D + K * L S := by
  apply Subtype.ext
  change blk 2 1 D * blk 1 0 S = blk 2 1 S * blk 1 0 D + blk 2 1 1 * blk 1 0 S
  simp [bm]
  funext n
  apply LinearMap.ext
  intro x
  funext r i
  by_cases hr : r = 2 <;> simp [blk,Pi.single_apply,hr,D,S]
  split <;> simp
  rw [Nat.cast_sub (by have : (0 : I n).val = 0 := rfl; omega : 1 ≤ i.val), Nat.cast_one]
  ring
lemma dp : B D * L P = 0 := by
  apply Subtype.ext
  funext n
  apply LinearMap.ext
  intro x
  funext r i
  by_cases hr : r = 2 <;> by_cases hi : i = 0 <;>
    simp [B,L,blk,D,P,Pi.single_apply,hr,hi]
lemma pp : B P * L P = K * L P := by
  apply Subtype.ext
  funext n
  apply LinearMap.ext
  intro x
  simp [B,L,K,blk,P,oneOp]
lemma qq : B Q * L Q = K * L Q := by
  apply Subtype.ext
  funext n
  apply LinearMap.ext
  intro x
  simp [B,L,K,blk,Q,oneOp]
lemma ps : B P * L S = 0 := by
  apply Subtype.ext
  funext n
  apply LinearMap.ext
  intro x
  simp [B,L,blk,P,S]
lemma sq : B S * L Q = 0 := by
  apply Subtype.ext
  funext n
  apply LinearMap.ext
  intro x
  funext r i
  by_cases hr : r = 2 <;> simp [B,L,blk,Q,S,hr,Pi.single_apply]
  split
  · simp
  · simp [Pi.single_apply, show (⟨i.val-1, by omega⟩ : I n) ≠ Fin.last n by
      intro h; have := congrArg Fin.val h; simp at this; omega]
lemma dq : B D * L Q = B Q * L D := by
  apply Subtype.ext
  funext n
  apply LinearMap.ext
  intro x
  funext r i
  by_cases hr : r = 2 <;> by_cases hi : i = Fin.last n <;>
    simp [B,L,blk,Q,D,Pi.single_apply,hr,hi]
lemma lv (a : Op) (h : a ∈ ops) (i : I n) :
    L a h • u 0 i = Pi.single 1 (a n (v i)) := by simp [act,L,blk,u]
@[simp] lemma ju (i : I n) : J • u 0 i = u 1 i := by simp [act,J,L,blk,u,oneOp]
@[simp] lemma ku (i : I n) : K • u 1 i = u 2 i := by simp [act,K,B,blk,u,oneOp]
@[simp] lemma eu (r t : Fin 3) (i : I n) :
    e r • u t i = if r = t then u t i else 0 := by
  by_cases h : r = t <;> simp [act,e,blk,u,oneOp,h,Pi.single_apply]
lemma du (i : I n) : L D • u 0 i = i.val • u 1 i := by
  rw [lv]
  funext r j
  by_cases hr : r = 1 <;> by_cases hj : j = i <;>
    simp [hr,hj,D,u,v,Pi.single_apply]
lemma su (i : I n) : L S • u 0 i =
    if h : i.val < n then u 1 ⟨i.val+1,by omega⟩ else 0 := by
  rw [lv]
  funext r j
  by_cases hr : r = 1 <;> split <;> simp [hr,S,u,v,Pi.single_apply]
  all_goals
    have : (0 : I n).val = 0 := rfl
    split <;> simp [Pi.single_apply, Fin.ext_iff] <;> (try split_ifs) <;> first | rfl | omega
lemma pu (i : I n) : L P • u 0 i = if i = 0 then u 1 i else 0 := by
  by_cases h : i = 0 <;> rw [lv] <;> simp [P,u,v,h,eq_comm (a := i),Pi.single_apply]
lemma qu (i : I n) : L Q • u 0 i = if i = Fin.last n then u 1 i else 0 := by
  by_cases h : i = Fin.last n <;> rw [lv] <;> simp [Q,u,v,h,eq_comm (a := i),Pi.single_apply]
lemma el (a : Op) (h : a ∈ ops) (r : Fin 3) :
    e r * L a h = if r = 1 then L a h else 0 := by
  apply Subtype.ext
  split <;> simp_all [e,L,bm,show oneOp = 1 from rfl]
lemma eb (a : Op) (h : a ∈ ops) (r : Fin 3) :
    e r * B a h = if r = 2 then B a h else 0 := by
  apply Subtype.ext
  split <;> simp_all [e,B,bm,show oneOp = 1 from rfl]
lemma le0 (a : Op) (h : a ∈ ops) : L a h * e 0 = L a h := by
  apply Subtype.ext
  simp [e,L,bm,show oneOp = 1 from rfl]
lemma be1 (a : Op) (h : a ∈ ops) : B a h * e 1 = B a h := by
  apply Subtype.ext
  simp [e,B,bm,show oneOp = 1 from rfl]
lemma ee (r t : Fin 3) : e r * e t = if r = t then e t else 0 := by
  apply Subtype.ext
  split <;> simp_all [e,bm,show oneOp = 1 from rfl]
lemma ue (x : M n) (k : ℕ)
    (h : B D • x = k • (K • x)) (i : I n) (hi : i.val ≠ k) : x 1 i = 0 := by
  simp only [act] at h
  have hh := congrFun (congrFun h 2) i
  simp [act,B,K,D,oneOp,blk] at hh
  exact hh.resolve_left hi
variable {E : Type} [AddCommGroup E] [Module A E]
structure Seq (f : M n →ₗ[A] E) (g : E →ₗ[A] M n) : Prop where
  inj : Function.Injective f
  sur : Function.Surjective g
  ex : LinearMap.range f = LinearMap.ker g
variable {f : M n →ₗ[A] E} {g : E →ₗ[A] M n}
lemma Seq.pre (H : Seq f g) {x : E} (h : g x = 0) : ∃ z, f z = x := by
  change x ∈ LinearMap.range f
  rw [H.ex]
  exact h
lemma Seq.cancel (H : Seq f g) {x y : E} (hx : e 1 • x = x) (hy : e 1 • y = y)
    (hg : g x = g y) (hk : K • x = K • y) : x = y := by
  obtain ⟨z,hz⟩ := H.pre (show g (x-y) = 0 by simp [hg])
  have he : e 1 • z = z := H.inj (by rw [map_smul,hz,smul_sub,hx,hy])
  have h : K • z = 0 := H.inj (by rw [map_smul,hz,smul_sub,hk,sub_self,map_zero])
  simp only [act] at h
  have hh := congrFun h 2
  simp [K,B,blk,oneOp] at hh
  have : z = 0 := by rw [← he]; simp [act,e,blk,hh]
  exact sub_eq_zero.mp (by rw [← hz,this,map_zero])
lemma Seq.lift (H : Seq f g) (y : E) (x : M n)
    (hy : e 1 • y = y) (hx : e 0 • x = x) (hg : g y = J • x) :
    ∃ z, e 0 • z = z ∧ g z = x ∧ J • z = y := by
  obtain ⟨t,ht⟩ := H.sur x
  obtain ⟨w,hw⟩ := H.pre (show g (y - J • t) = 0 by simp [ht,hg])
  let b : M n := Pi.single 0 (w 1)
  have hb : J • b = e 1 • w := by simp [b,act,J,L,e,blk]
  have hf : g (f b) = 0 := LinearMap.mem_ker.mp (H.ex ▸ (show f b ∈ LinearMap.range f from ⟨b,rfl⟩))
  refine ⟨e 0 • (t + f b), ?_, ?_, ?_⟩
  · rw [← mul_smul,ee,if_pos rfl]
  · rw [map_smul,map_add,ht,hf,add_zero,hx]
  · rw [← mul_smul,le0,smul_add,← map_smul,hb,map_smul,hw,smul_sub,hy,
      ← mul_smul,el,if_pos rfl]
    abel
lemma Seq.eigen (H : Seq f g) (y : E) (k : ℕ) (hg : g y = 0)
    (hd : B D • y = k • (K • y)) :
    (k > n → K • y = 0) ∧ B Q • y = if k = n then K • y else 0 := by
  obtain ⟨z,rfl⟩ := H.pre hg
  have h : B D • z = k • (K • z) := H.inj (by rw [map_smul,map_nsmul,map_smul,hd])
  simp only [← map_smul]
  constructor
  · intro hn
    have hz : z 1 = 0 := funext fun i => ue z k h i (by omega)
    simp [act,K,B,blk,hz]
  · split
    · subst k
      have hz : Pi.single (Fin.last n) (z 1 (Fin.last n)) = z 1 := by
        funext i
        by_cases hi : i = Fin.last n
        · simp [hi]
        · simp [hi,ue z n h i (by simpa [Fin.ext_iff] using hi)]
      congr 1
      simp [act,K,B,Q,blk,oneOp,hz]
    · have hz := ue z k h (Fin.last n) (by simp; omega)
      simp [act,B,Q,blk,hz]
lemma fixL (a : Op) (h : a ∈ ops) (x : E) : e 1 • (L a h • x) = L a h • x := by
  rw [← mul_smul,el,if_pos rfl]
lemma move (a : Op) (h : a ∈ ops) (x : E) : B a h • (J • x) = K • (L a h • x) := by
  rw [← mul_smul,DJ,mul_smul]
lemma start (H : Seq f g) :
    ∃ x, e 0 • x = x ∧ g x = u 0 0 ∧ L P • x = J • x ∧ L D • x = 0 := by
  obtain ⟨t,ht⟩ := H.sur (u 0 0)
  obtain ⟨x,xe,xg,xj⟩ := H.lift (L P • t) (u 0 0) (fixL ..) (by simp)
    (by rw [map_smul,ht,pu,if_pos rfl,ju])
  refine ⟨x,xe,xg,?_,?_⟩
  · apply H.cancel (fixL ..) (fixL ..)
    · rw [map_smul,map_smul,xg,pu,if_pos rfl,ju]
    rw [← move,xj,← mul_smul,pp,mul_smul]
  · apply H.cancel (fixL ..) (smul_zero _)
    · rw [map_smul,xg,du,map_zero]; simp
    rw [← move,xj,← mul_smul,dp,zero_smul,smul_zero]
lemma nextD (x : E) (i : ℕ) (h : L D • x = i • (J • x)) :
    B D • (L S • x) = (i+1) • (K • (L S • x)) := by
  rw [← mul_smul,ds,add_smul,mul_smul,h,smul_comm (B S) i,move,mul_smul,add_smul,one_smul]
def Good (g : E →ₗ[A] M n) (i : ℕ) (x : E) : Prop :=
  ∀ hi : i ≤ n, e 0 • x = x ∧ g x = u 0 ⟨i,by omega⟩ ∧
    L D • x = i • (J • x) ∧ L P • x = if i = 0 then J • x else 0
lemma step (H : Seq f g) (i : ℕ) (x : E) (hx : Good g i x) :
    ∃ y, Good g (i+1) y ∧ (i < n → J • y = L S • x) := by
  by_cases hi : i < n
  · obtain ⟨_,xg,xd,_⟩ := hx hi.le
    let j : I n := ⟨i+1,by omega⟩
    obtain ⟨y,ye,yg,yj⟩ := H.lift (L S • x) (u 0 j) (fixL ..) (by simp)
      (by rw [map_smul,xg,su,dif_pos hi,ju])
    refine ⟨y,fun _ => ⟨ye,yg,?_,?_⟩,fun _ => yj⟩
    · apply H.cancel (fixL ..) (by rw [smul_comm (e 1) (i+1),fixL])
      · rw [map_smul,map_nsmul,map_smul,yg,du,ju]
      rw [← move,smul_comm K (i+1),yj,nextD x i xd]
    · rw [if_neg (by omega)]
      apply H.cancel (fixL ..) (smul_zero _)
      · rw [map_smul,yg,pu,if_neg (by simp [j,Fin.ext_iff]),map_zero]
      rw [← move,yj,← mul_smul,ps,zero_smul,smul_zero]
  · exact ⟨0,fun h => by omega,fun h => (hi h).elim⟩
lemma lastS (H : Seq f g) (x : E) (xg : g x = u 0 (Fin.last n))
    (xd : L D • x = n • (J • x)) : L S • x = 0 := by
  have hg : g (L S • x) = 0 := by rw [map_smul,xg,su,dif_neg (by simp)]
  apply H.cancel (fixL ..) (smul_zero _) (by rw [hg,map_zero])
  rw [smul_zero]
  exact (H.eigen _ _ hg (nextD x n xd)).1 (by omega)
lemma endQ (H : Seq f g) (i : I n) (x : E) (xg : g x = u 0 i)
    (xd : L D • x = i.val • (J • x)) :
    L Q • x = if i = Fin.last n then J • x else 0 := by
  have hd : B D • (L Q • x) = i.val • (K • (L Q • x)) := by
    rw [← mul_smul,dq,mul_smul,xd,smul_comm (B Q) i.val,move]
  have hq : B Q • (L Q • x) = K • (L Q • x) := by rw [← mul_smul,qq,mul_smul]
  split
  next hi =>
    have hg : g (L Q • x) = g (J • x) := by rw [map_smul,map_smul,xg,qu,if_pos hi,ju]
    apply H.cancel (fixL ..) (fixL ..) hg
    have hh := (H.eigen (L Q • x - J • x) i.val (by rw [map_sub,hg,sub_self])
      (by rw [smul_sub,hd,move,xd,smul_comm K i.val,smul_sub,smul_sub])).2
    rw [if_pos (by simp [hi]),smul_sub,hq,move,sub_self,smul_sub] at hh
    exact sub_eq_zero.mp hh.symm
  next hi =>
    have hg : g (L Q • x) = 0 := by rw [map_smul,xg,qu,if_neg hi]
    apply H.cancel (fixL ..) (smul_zero _) (by rw [hg,map_zero])
    rw [smul_zero,← hq,(H.eigen _ _ hg hd).2,if_neg (by simpa [Fin.ext_iff] using hi)]
lemma lifts (H : Seq f g) :
    ∃ w : I n → E, (∀ i, e 0 • w i = w i) ∧ (∀ i, g (w i) = u 0 i) ∧
    ∀ (s : M n →+ E), (∀ i, s (u 1 i) = J • w i) →
      ∀ a (h : a ∈ ops) i, s (L a h • u 0 i) = L a h • w i := by
  classical
  obtain ⟨x,xe,xg,xp,xd⟩ := start H
  let z : ∀ i, {y : E // Good g i y} := Nat.rec
    ⟨x,fun _ => ⟨xe,xg,by exact xd.trans (zero_nsmul _).symm,by rw [xp,if_pos rfl]⟩⟩
    (fun i t => ⟨_,(step H i t.1 t.2).choose_spec.1⟩)
  let w : I n → E := fun i => (z i.val).1
  have hw (i : I n) := (z i.val).2 (by omega)
  refine ⟨w,fun i => (hw i).1,fun i => (hw i).2.1,?_⟩
  intro s hs a h i
  have xg' : g (w i) = u 0 i := (hw i).2.1
  have xd' : L D • w i = i.val • (J • w i) := (hw i).2.2.1
  rcases h with rfl | rfl | rfl | rfl | rfl
  · rw [ju,hs]
  · rw [du,map_nsmul,hs,xd']
  · rw [su]
    split
    next hi =>
      rw [hs]
      exact (step H i.val (z i.val).1 (z i.val).2).choose_spec.2 hi
    next hi =>
      have he : i = Fin.last n := Fin.ext (by simp; omega)
      subst i
      rw [map_zero,lastS H _ xg' xd']
  · rw [pu,apply_ite s,hs,map_zero]
    have hp : L P • w i = if i.val = 0 then J • w i else 0 := (hw i).2.2.2
    rw [hp]; simp only [Fin.val_eq_zero_iff]
  · rw [qu,apply_ite s,hs,map_zero,endQ H i _ xg' xd']
def bas (n : ℕ) : Basis (Σ _ : Fin 3, I n) ℂ (M n) :=
  Pi.basis fun _ => Pi.basisFun ℂ (I n)
lemma bu (r : Fin 3) (i : I n) : bas n ⟨r,i⟩ = u r i := by
  simp [bas,Pi.basis_apply,Pi.basisFun_apply,u,v]
section
variable [Module ℂ E] [IsScalarTower ℂ A E]
lemma ac (a : A) (c : ℂ) (x : E) : a • (c • x) = c • (a • x) := by
  rw [← algebraMap_smul A c,← algebraMap_smul A c,← mul_smul,← mul_smul,Algebra.commutes]
lemma commute (s : M n →ₗ[ℂ] E) (a : A)
    (h : ∀ r i, s (a • u r i) = a • s (u r i)) (x : M n) :
    s (a • x) = a • s x := by
  rw [← (bas n).sum_repr x,Finset.smul_sum,map_sum,map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  rintro ⟨r,i⟩ _
  rw [bu,ac,map_smul,h,map_smul,ac]
lemma extend (s : M n →ₗ[ℂ] E)
    (h : ∀ a (ha : a ∈ gens) x, s ((⟨a,subset_adjoin ha⟩ : A) • x) =
      (⟨a,subset_adjoin ha⟩ : A) • s x) (a : A) (x : M n) : s (a • x) = a • s x := by
  obtain ⟨a,ha⟩ := a
  change a ∈ Algebra.adjoin ℂ gens at ha
  induction ha using Algebra.adjoin_induction generalizing x with
  | mem a ha => exact h a ha x
  | algebraMap c =>
    change s (algebraMap ℂ A c • x) = algebraMap ℂ A c • s x
    rw [algebraMap_smul,algebraMap_smul,map_smul]
  | add a b ha hb ih jh =>
    change s (((⟨a,ha⟩ : A) + ⟨b,hb⟩) • x) = ((⟨a,ha⟩ : A) + ⟨b,hb⟩) • s x
    rw [add_smul,add_smul,map_add,ih,jh]
  | mul a b ha hb ih jh =>
    change s (((⟨a,ha⟩ : A) * ⟨b,hb⟩) • x) = ((⟨a,ha⟩ : A) * ⟨b,hb⟩) • s x
    rw [mul_smul,mul_smul,ih,jh]
lemma generate (s : M n →ₗ[ℂ] E) (w : I n → E)
    (we : ∀ i, e 0 • w i = w i)
    (s0 : ∀ i, s (u 0 i) = w i) (s1 : ∀ i, s (u 1 i) = J • w i)
    (s2 : ∀ i, s (u 2 i) = K • (J • w i))
    (sl : ∀ a (h : a ∈ ops) i, s (L a h • u 0 i) = L a h • w i) :
    ∀ a : A, ∀ x, s (a • x) = a • s x := by
  have se (r t : Fin 3) (i : I n) : s (e r • u t i) = e r • s (u t i) := by
    rw [eu,apply_ite s,map_zero]
    fin_cases t
    · change (if r = 0 then s (u 0 i) else 0) = e r • s (u 0 i)
      rw [s0]
      conv => rhs; rw [← we i,← mul_smul,ee]
      split <;> simp [we]
    · change (if r = 1 then s (u 1 i) else 0) = e r • s (u 1 i)
      rw [s1,← mul_smul,el]
      split <;> simp
    · change (if r = 2 then s (u 2 i) else 0) = e r • s (u 2 i)
      rw [s2,← mul_smul (e r) K,eb]
      split <;> simp
  have other (a : A) (r t : Fin 3) (i : I n) (ha : a * e r = a) (ht : r ≠ t) :
      s (a • u t i) = a • s (u t i) := by
    rw [← ha,mul_smul,mul_smul,← se,eu,if_neg ht,map_zero,smul_zero,smul_zero,map_zero]
  have sk : ∀ x, s (K • x) = K • s x := by
    apply commute
    intro t i
    by_cases h : 1 = t
    · subst t; rw [ku,s2,s1]
    exact other K 1 t i (be1 ..) h
  apply extend
  intro a ha
  rcases ha with ((⟨r,rfl⟩ | ⟨b,hb,rfl⟩) | ⟨b,hb,rfl⟩)
  · exact commute s (e r) (se r)
  · apply commute s (L b hb)
    intro t i
    by_cases h : 0 = t
    · subst t; rw [sl,s0]
    exact other _ 0 t i (le0 ..) h
  · apply commute s (B b hb)
    intro t i
    by_cases h : 1 = t
    · subst t; rw [← ju,move,sk,sl,ju,s1,move]
    exact other _ 1 t i (be1 ..) h
end
open OMA.S_mo_513923
lemma extM {m : ℕ} (a b : M n →ₗ[A] M m)
    (h : ∀ i, a (u 0 i) = b (u 0 i)) : a = b := by
  have he : a.restrictScalars ℂ = b.restrictScalars ℂ := by
    apply (bas n).ext
    rintro ⟨r,i⟩
    rw [bu,LinearMap.restrictScalars_apply,LinearMap.restrictScalars_apply]
    have h1 : a (u 1 i) = b (u 1 i) := by rw [← ju,map_smul,map_smul,h]
    have h2 : a (u 2 i) = b (u 2 i) := by rw [← ku,map_smul,map_smul,h1]
    fin_cases r
    · exact h i
    · exact h1
    · exact h2
  exact LinearMap.ext fun x => DFunLike.congr_fun he x
lemma rigid (n : ℕ) : IsRigid A (M n) := by
  intro E _ _ f g hf hg he
  letI : Module ℂ E := Module.compHom E (algebraMap ℂ A)
  letI : IsScalarTower ℂ A E := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  obtain ⟨w,we,wg,wl⟩ := lifts (show Seq f g from ⟨hf,hg,he⟩)
  let t : (Σ _ : Fin 3, I n) → E := fun p =>
    if p.1 = 0 then w p.2 else if p.1 = 1 then J • w p.2 else K • (J • w p.2)
  let s := (bas n).constr ℂ t
  have st (r : Fin 3) (i : I n) : s (u r i) = t ⟨r,i⟩ := by
    rw [← bu]; exact Basis.constr_basis _ _ _ _
  have s0 (i) : s (u 0 i) = w i := st 0 i
  have s1 (i) : s (u 1 i) = J • w i := st 1 i
  have s2 (i) : s (u 2 i) = K • (J • w i) := st 2 i
  let a : M n →ₗ[A] E := { s.toAddMonoidHom with
    map_smul' := generate s w we s0 s1 s2 (wl s.toAddMonoidHom s1) }
  refine ⟨a,extM _ _ fun i => ?_⟩
  change g (s (u 0 i)) = u 0 i
  rw [s0,wg]

lemma lgen (a : Op) (h : a ∈ ops) (y : M n) : L a h • y = Pi.single 1 (a n (y 0)) := by
  simp [act, L, blk]
lemma e0gen (y : M n) : e 0 • y = Pi.single 0 (y 0) := by
  simp [act, e, blk, oneOp]

section hom
variable {m : ℕ} (f : M n →ₗ[A] M m)
def co (i : I n) (j : I m) : ℂ := f (u 0 i) 0 j
lemma fF (i : I n) : f (u 0 i) = Pi.single 0 (fun j => co f i j) := by
  have h := map_smul f (e 0) (u 0 i)
  rw [eu, if_pos rfl, e0gen] at h
  exact h
lemma f1 (i : I n) : f (u 1 i) = Pi.single 1 (fun j => co f i j) := by
  rw [← ju, map_smul, lgen]; rfl
lemma fL (a : Op) (h : a ∈ ops) (i : I n) :
    f (L a h • u 0 i) = Pi.single 1 (a m (fun j => co f i j)) := by
  rw [map_smul, lgen]; rfl
lemma cD (i : I n) (j : I m) (h : i.val ≠ j.val) : co f i j = 0 := by
  have H := fL f D (by simp [ops]) i
  rw [du, map_nsmul, f1] at H
  have H2 := congrFun (congrFun H 1) j
  simp [D] at H2
  tauto
lemma cS (i : I n) (j : I m) (hi : i.val < n) (hj : j.val < m) :
    co f ⟨i.val+1, by omega⟩ ⟨j.val+1, by omega⟩ = co f i j := by
  have H := fL f S (by simp [ops]) i
  rw [su, dif_pos hi, f1] at H
  have H2 := congrFun (congrFun H 1) ⟨j.val+1, by omega⟩
  simp [S] at H2
  exact H2
lemma cQ (i : I n) (j : I m) : (j = Fin.last m → i ≠ Fin.last n → co f i j = 0) ∧
    (i = Fin.last n → j ≠ Fin.last m → co f i j = 0) := by
  have H := fL f Q (by simp [ops]) i
  rw [qu] at H
  by_cases hi : i = Fin.last n
  · rw [if_pos hi, f1] at H
    have H2 := congrFun (congrFun H 1) j
    by_cases hj : j = Fin.last m <;> simp [Q, hi, hj, Pi.single_apply] at H2 ⊢
    omega
  · rw [if_neg hi, map_zero] at H
    have H2 := congrFun (congrFun H 1) j
    by_cases hj : j = Fin.last m <;> simp [Q, hi, hj, Pi.single_apply] at H2 ⊢
    gcongr
lemma diag (k : ℕ) (hn : k ≤ n) (hm : k ≤ m) :
    co f ⟨k, by omega⟩ ⟨k, by omega⟩ = co f 0 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact (cS f ⟨k, by omega⟩ ⟨k, by omega⟩ (by simp; omega) (by simp; omega)).trans
      (ih (by omega) (by omega))
lemma allc (i : I n) (j : I m) : co f i j = if i.val = j.val then co f 0 0 else 0 := by
  split
  next h =>
    obtain ⟨i, hi⟩ := i
    obtain ⟨j, hj⟩ := j
    simp at h
    subst h
    exact diag f i (by omega) (by omega)
  next h => exact cD f i j h
lemma orth (h : n ≠ m) : f = 0 := by
  have h0 : co f 0 0 = 0 := by
    rcases Nat.lt_or_gt_of_ne h with h | h
    · rw [← diag f n le_rfl h.le]
      exact (cQ f (Fin.last n) ⟨n, by omega⟩).2 rfl (by simp [Fin.ext_iff]; omega)
    · rw [← diag f m h.le le_rfl]
      exact (cQ f ⟨m, by omega⟩ (Fin.last m)).1 rfl (by simp [Fin.ext_iff]; omega)
  apply extM
  intro i
  rw [fF]
  have : (fun j => co f i j) = 0 := funext fun j => by rw [allc, h0]; simp
  rw [this]
  simp
end hom
lemma am (c : ℂ) (y : M n) : algebraMap ℂ A c • y = c • y := rfl
lemma brick (f : M n →ₗ[A] M n) : ∃ c : ℂ, ∀ x : M n, f x = algebraMap ℂ A c • x := by
  obtain ⟨c, hc⟩ : ∃ c, co f 0 0 = c := ⟨_, rfl⟩
  refine ⟨c, fun x => ?_⟩
  let b : M n →ₗ[A] M n :=
    { toFun := fun x => algebraMap ℂ A c • x
      map_add' := fun x y => smul_add _ x y
      map_smul' := fun a x => by
        simp only [RingHom.id_apply]
        rw [← mul_smul, ← mul_smul, Algebra.commutes] }
  have hb : ∀ y, b y = c • y := fun y => am c y
  have : f = b := by
    apply extM
    intro i
    rw [fF, hb]
    funext r j
    have := allc f i j
    rw [hc] at this
    by_cases hr : r = 0 <;> by_cases hj : j = i <;>
      simp [co, u, v, Pi.single_apply, hr, hj] at this ⊢
    all_goals grind
  rw [this]
  exact am c x
end
end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_513923.main := by
  refine ⟨ℂ, inferInstance, Complex.isAlgClosed, OMA_Helpers.A, inferInstance, inferInstance,
    OMA_Helpers.fa, fun i => OMA_Helpers.M (Encodable.encode i), fun i => inferInstance,
    fun i => inferInstance, fun i => ?_, fun i => ⟨inferInstance, OMA_Helpers.brick⟩,
    fun i => OMA_Helpers.rigid _, fun i j hij f => OMA_Helpers.orth f ?_⟩
  · exact Module.Finite.of_restrictScalars_finite ℂ OMA_Helpers.A _
  · exact fun h => hij (Encodable.encode_injective h)
