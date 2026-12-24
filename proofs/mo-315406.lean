import OMAStatements.S_mo_315406
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.Tactic.Abel
open OMA.S_mo_315406
open scoped TensorProduct
noncomputable section
variable {A B C X : Type} [AddCommGroup X]
variable {K G Q : Type} [Group K] [Group G] [Group Q]
@[simp] theorem eval_gen [AddCommGroup B] (f : A → B) (x : A) :
    lin f (gen x) = f x := by
  simp [lin, gen, zmultiplesHom_apply]

@[simp] theorem send_gen (f : A → B) (x : A) : send f (gen x) = gen (f x) :=
  eval_gen _ _
open Word
theorem onGen [AddCommGroup B] {f g : Chains A →+ B}
    (h : ∀ x, f (gen x) = g (gen x)) : f = g := by
  apply Finsupp.addHom_ext'
  intro x
  apply AddMonoidHom.ext_int
  exact h x

theorem byGen {P : Chains A → Prop} (z : Chains A) (hz : P 0)
    (ha : ∀ x y, P x → P y → P (x + y))
    (hs : ∀ (k : ℤ) x, P x → P (k • x)) (hg : ∀ x, P (gen x)) : P z := by
  induction z using Finsupp.induction_linear with
  | zero => exact hz
  | add x y hx hy => exact ha x y hx hy
  | single x k =>
    have h : Finsupp.single x k = k • gen x := by
      change Finsupp.singleAddHom x (k : ℤ) = k • Finsupp.singleAddHom x (1 : ℤ)
      rw [← map_zsmul]
      simp
    rw [h]
    exact hs _ _ (hg _)

theorem at_pt (a : A) (b : B) : gen (pt a b) = inc a (gen b) := (send_gen _ _).symm
theorem at_push (a : A) (t : Word A B) : gen (push a t) = cone a (gen t) := (send_gen _ _).symm
variable (d : Chains B →+ Chains B)
@[simp] theorem drop_inc (a : A) (z : Chains B) : dropV (inc a z) = z := by
  have h : dropV.comp (inc a) = AddMonoidHom.id (Chains B) := by
    apply onGen
    intro b
    simp [inc, dropV]
  exact DFunLike.congr_fun h z

@[simp] theorem drop_cone (a : A) (z : Chains (Word A B)) : dropV (cone a z) = 0 := by
  have h : dropV.comp (cone a) = (0 : Chains (Word A B) →+ Chains B) := by
    apply onGen
    intro t
    simp [cone, dropV]
  exact DFunLike.congr_fun h z

theorem d_inc (a : A) (z : Chains B) : total d (inc a z) = inc a (d z) := by
  have h : (total d).comp (inc a) = (inc a).comp d := by
    apply onGen
    intro b
    simp [inc, total, face]
  exact DFunLike.congr_fun h z

theorem d_cone (a : A) (z : Chains (Word A B)) :
    total d (cone a z) = z - cone a (total d z) - inc a (dropV z) := by
  have h : (total d).comp (cone a) =
      AddMonoidHom.id _ - (cone a).comp (total d) - (inc a).comp dropV := by
    apply onGen
    intro t
    simp [cone, total, face]
  exact DFunLike.congr_fun h z

theorem drop_d (z : Chains (Word A B)) : dropV (total d z) = d (dropV z) := by
  have h : dropV.comp (total d (A := A)) = d.comp dropV := by
    apply onGen
    intro t
    cases t with
    | pt a b =>
      rw [at_pt]
      change dropV (total d (inc a (gen b))) = d (dropV (inc a (gen b)))
      rw [d_inc, drop_inc, drop_inc]
    | push a t =>
      rw [at_push]
      change dropV (total d (cone a (gen t))) = d (dropV (cone a (gen t)))
      rw [d_cone, map_sub, map_sub, drop_cone, drop_inc, drop_cone, map_zero, sub_zero, sub_self]
  exact DFunLike.congr_fun h z

theorem square (hd : ∀ z, d (d z) = 0) (z : Chains (Word A B)) :
    total d (total d z) = 0 := by
  have h : (total d (A := A)).comp (total d) = 0 := by
    apply onGen
    intro x
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.zero_apply]
    induction x with
    | pt a b => rw [at_pt, d_inc, d_inc, hd, map_zero]
    | push a t ih =>
      rw [at_push, d_cone, map_sub, map_sub, d_cone, d_inc, drop_d, ih, map_zero]
      abel
  exact DFunLike.congr_fun h z

theorem naturalD (f : A → A) (g : B → B) (hd : ∀ x, d (send g x) = send g (d x))
    (z : Chains (Word A B)) :
    total d (send (relabel f g) z) = send (relabel f g) (total d z) := by
  let T := send (relabel f g)
  have hi (a : A) (x : Chains B) : T (inc a x) = inc (f a) (send g x) := by
    have e : T.comp (inc a) = (inc (f a)).comp (send g) := by
      apply onGen
      intro b
      simp [T, inc, relabel]
    exact DFunLike.congr_fun e x
  have hc (a : A) (x : Chains (Word A B)) : T (cone a x) = cone (f a) (T x) := by
    have e : T.comp (cone a) = (cone (f a)).comp T := by
      apply onGen
      intro b
      simp [T, cone, relabel]
    exact DFunLike.congr_fun e x
  have hp (x : Chains (Word A B)) : dropV (T x) = send g (dropV x) := by
    have e : dropV.comp T = (send g).comp dropV := by
      apply onGen
      intro b
      cases b <;> simp [T, relabel, dropV]
    exact DFunLike.congr_fun e x
  have e : (total d).comp T = T.comp (total d) := by
    apply onGen
    intro t
    simp only [AddMonoidHom.comp_apply]
    induction t with
    | pt a b => rw [at_pt, hi, d_inc, hd, d_inc, hi]
    | push a t ih => rw [at_push, hc, d_cone, d_cone, map_sub, map_sub, hc, hi, hp, ih]
  exact DFunLike.congr_fun e z

theorem basic {P : A → Prop} (x : A) (h : P x) : gen x ∈ spanZ P :=
  AddSubgroup.subset_closure ⟨x, h, rfl⟩

theorem move {P : A → Prop} [AddCommGroup B] {U : AddSubgroup B}
    (f : Chains A →+ B) (h : ∀ x, P x → f (gen x) ∈ U)
    {z : Chains A} (hz : z ∈ spanZ P) : f z ∈ U := by
  have le : spanZ P ≤ U.comap f := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨x,hx,rfl⟩
    exact h x hx
  exact le hz

theorem moveBasis {P : A → Prop} {R : B → Prop} (f : A → B)
    (h : ∀ x, P x → R (f x)) {z : Chains A} (hz : z ∈ spanZ P) : send f z ∈ spanZ R :=
  move (send f) (fun x hx => by rw [send_gen]; exact basic _ (h x hx)) hz

def wt (w : B → ℕ) (x : Word A B) := col x + w (lastB x)

theorem graded (w : B → ℕ)
    (hd : ∀ b, d (gen b) ∈ spanZ (fun y => w y + 1 = w b)) (x : Word A B) :
    total d (gen x) ∈ spanZ (fun y => wt w y + 1 = wt w x ∧ col y ≤ col x) := by
  induction x with
  | pt a b =>
    rw [at_pt, d_inc]
    exact moveBasis (pt a) (fun y hy => by simp [wt, col, lastB, hy]) (hd b)
  | push a t ih =>
    rw [at_push, d_cone]
    apply AddSubgroup.sub_mem
    · apply AddSubgroup.sub_mem
      · apply basic
        simp [wt, col, lastB, Nat.add_right_comm]
      · apply moveBasis (push a) _ ih
        rintro y ⟨h,le⟩
        simp only [wt, col, lastB] at *
        constructor <;> omega
    · cases t with
      | pt c b =>
        rw [at_pt, drop_inc, ← at_pt]
        apply basic
        simp [wt, col, lastB, Nat.add_comm]
      | push c t => rw [at_push, drop_cone, map_zero]; exact AddSubgroup.zero_mem _

omit [Group G] in
theorem gradedBar (x : Word G Unit) :
    barD G (gen x) ∈ spanZ (fun y => col y + 1 = col x) := by
  have h := graded 0 (fun _ : Unit => 0) (fun _ => AddSubgroup.zero_mem _) x
  exact move (AddMonoidHom.id _) (fun y hy => basic y (by simpa [wt] using hy.1)) h

theorem drop_mem {w : B → ℕ} {n : ℕ} {z : Chains (Word A B)}
    (hz : z ∈ spanZ (fun x => wt w x = n)) :
    dropV z ∈ spanZ (fun b => w b = n) := by
  apply move dropV _ hz
  intro t h
  cases t with
  | pt a b => rw [at_pt, drop_inc]; exact basic _ (by simpa [wt,col,lastB] using h)
  | push a t => rw [at_push, drop_cone]; exact AddSubgroup.zero_mem _

def root (Q G : Type) [Group Q] [Group G] : Basis Q G := pt 1 (pt 1 ())
def homot (Q G : Type) [Group Q] [Group G] : Chains (Basis Q G) →+ Chains (Basis Q G) :=
  cone 1 + (inc 1).comp ((cone 1).comp dropV)

theorem contract (z : Chains (Basis Q G)) :
    doubleD Q G (homot Q G z) + homot Q G (doubleD Q G z) =
      z - aug Q G z • gen (root Q G) := by
  have unitEq (v : Chains Unit) : lin (fun _ : Unit => (1 : ℤ)) v • gen () = v := by
    refine byGen (P := fun x => lin (fun _ : Unit => (1 : ℤ)) x • gen () = x) v (by simp) ?_ ?_ ?_
    · intro x y hx hy
      rw [map_add, add_smul, hx, hy]
    · intro k x hx
      rw [map_zsmul, zsmul_eq_mul, mul_smul, hx]; simp
    · intro x
      simp
  have h (u : Chains (Word G Unit)) :
      barD G (cone 1 u) + cone 1 (barD G u) = u - inc 1 (dropV u) := by
    unfold barD
    rw [d_cone]
    abel
  simp only [homot, AddMonoidHom.add_apply, AddMonoidHom.comp_apply, map_add,
    doubleD, d_cone, d_inc, drop_d, aug, root, at_pt, ← map_zsmul, unitEq]
  have e := congrArg (inc (1 : Q) (B := Word G Unit)) (h (dropV z))
  rw [map_add, map_sub] at e
  rw [show inc (1 : Q) (barD G (cone 1 (dropV z))) =
      inc 1 (dropV z) - inc 1 (inc 1 (dropV (dropV z))) - inc 1 (cone 1 (barD G (dropV z))) from
      eq_sub_of_add_eq e]
  abel

theorem homot_mem {n : ℕ} {z : Chains (Basis Q G)}
    (hz : z ∈ spanZ (fun x => degree x = n)) :
    homot Q G z ∈ spanZ (fun x => degree x = n+1) := by
  have hp : dropV z ∈ spanZ (fun b => col b = n) := drop_mem (w := col) hz
  apply AddSubgroup.add_mem
  · apply moveBasis (push 1) _ hz
    intro x h
    simp [degree,col,lastB] at *; omega
  · apply moveBasis (pt 1)
    · intro x h
      simp [degree,col,lastB]
      exact h
    · exact moveBasis (R := fun x => col x = n+1) (push 1) (fun x h => by simp [col,h]) hp

theorem gen_action (π : G →* Q) (g : G) (x : Basis Q G) :
    degree (translate π g x) = degree x ∧ col (translate π g x) = col x := by
  have hc {U V : Type} (f : U → U) (s : V → V) (t : Word U V) :
      col (relabel f s t) = col t ∧ lastB (relabel f s t) = s (lastB t) := by
    induction t <;> simp_all [col,lastB,relabel]
  simp [degree,translate,(hc _ _ _).1,(hc _ _ _).2]

theorem same {P : A → Prop} [AddCommGroup B] {f g : Chains A →+ B}
    (h : ∀ x, P x → f (gen x) = g (gen x)) {z : Chains A} (hz : z ∈ spanZ P) :
    f z = g z := by
  have e : (f - g) z ∈ (⊥ : AddSubgroup B) :=
    move (f - g) (fun x hx => by simp [h x hx]) hz
  exact sub_eq_zero.mp (show f z - g z = 0 from e)

theorem freeResolution (π : G →* Q) : Resolution π (doubleD Q G) (aug Q G) (piece Q G) := by
  classical
  have full (n k : ℕ) (h : n ≤ k) :
      piece Q G n k = spanZ (fun x => degree x = n) := by
    unfold piece
    congr 1
    funext x
    apply propext
    unfold degree
    omega
  have dg (x : Basis Q G) : doubleD Q G (gen x) ∈
      spanZ (fun y => degree y + 1 = degree x ∧ col y ≤ col x) :=
    graded (barD G) col gradedBar x
  refine ⟨?_, ?_, ?_, fun _ _ => rfl, ?_, full, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    have e (b : Word G Unit) : relabel (fun t => (1 : G)*t) id b = b := by
      induction b <;> simp_all [relabel]
    unfold translate
    induction x <;> simp_all [relabel]
  · intro g h x
    have e (b : Word G Unit) : relabel (fun t => (g*h)*t) id b =
        relabel (g*·) id (relabel (h*·) id b) := by
      induction b <;> simp_all [relabel,mul_assoc]
    unfold translate
    induction x <;> simp_all [relabel,mul_assoc]
  · intro g x hx
    have e (b : Word G Unit) : relabel (g*·) id b = b → g = 1 := by
      cases b <;> simp [relabel]
      grind
    unfold translate at hx
    induction x with
    | pt a b => exact e b (Word.pt.inj hx).2
    | push a t ih => exact ih (Word.push.inj hx).2
  · intro n k l h
    apply AddSubgroup.closure_mono
    rintro z ⟨x, ⟨hx,hk⟩, rfl⟩
    exact ⟨x, ⟨hx,hk.trans h⟩,rfl⟩
  · intro n k g z hz
    exact moveBasis (translate π g) (fun x hx => by
      rw [(gen_action π g x).1,(gen_action π g x).2]; exact hx) hz
  · intro n k
    let P := lin (fun x : Basis Q G => if degree x = n ∧ col x ≤ k then gen x else 0)
    refine ⟨P, ?_, ?_, ?_⟩
    · intro g z
      have e : P.comp (act π g) = (act π g).comp P := by
        apply onGen
        intro x
        simp only [AddMonoidHom.comp_apply,P,act,send_gen,eval_gen,
          (gen_action π g x).1,(gen_action π g x).2]
        split <;> simp
      exact DFunLike.congr_fun e z
    · intro z
      refine byGen (P := fun y => P y ∈ piece Q G n k) z (by simp) ?_ ?_ ?_
      · intro x y hx hy
        rw [map_add]
        exact AddSubgroup.add_mem _ hx hy
      · intro k x hx
        rw [map_zsmul]
        exact AddSubgroup.zsmul_mem _ hx _
      · intro x
        simp only [P,eval_gen]
        split
        · exact basic x (by assumption)
        · exact AddSubgroup.zero_mem _
    · intro z hz
      exact same (f := P) (g := AddMonoidHom.id _) (fun x hx => by simp [P,hx]) hz
  · exact square (barD G) (square 0 (fun _ => rfl))
  · intro g
    exact naturalD (barD G) _ _ (naturalD 0 _ _ (fun x => by simp))
  · intro n k z hz
    apply move (doubleD Q G) _ hz
    rintro x ⟨hx,hk⟩
    apply move (AddMonoidHom.id _) _ (dg x)
    rintro y ⟨hy,hl⟩
    exact basic y ⟨by omega, hl.trans hk⟩
  · intro z hz
    apply same (f := doubleD Q G) (g := 0) _ hz
    rintro x ⟨hx,_⟩
    have h : doubleD Q G (gen x) ∈ (⊥ : AddSubgroup (Chains (Basis Q G))) := by
      apply move (AddMonoidHom.id _) _ (dg x)
      rintro y ⟨hy,_⟩
      omega
    exact h
  · intro g z
    have h : (aug Q G).comp (act π g) = aug Q G := by
      apply onGen
      intro x
      cases x with
      | pt a b => cases b <;> simp [aug,act,translate,relabel,dropV]
      | push a t => simp [aug,act,translate,relabel,dropV]
    exact DFunLike.congr_fun h z
  · intro a
    refine ⟨a • gen (root Q G), AddSubgroup.zsmul_mem _ (basic _ ?_) _, ?_⟩
    · simp [root,degree,col,lastB]
    · simp [root,aug,dropV]
  · intro z
    simp only [aug, doubleD, barD, AddMonoidHom.comp_apply, drop_d, AddMonoidHom.zero_apply, map_zero]
  · intro n z hz hd he
    rw [full _ _ le_rfl] at hz
    have ha : aug Q G z = 0 := by
      by_cases hn : n = 0
      · exact he hn
      apply same (f := aug Q G) (g := 0) _ hz
      intro x hx
      cases x with
      | pt a b => cases b <;> simp_all [degree,col,lastB,aug,dropV]
      | push a t => simp [aug,dropV]
    refine ⟨homot Q G z, by rw [full _ _ le_rfl]; exact homot_mem hz, ?_⟩
    simpa [hd,ha] using contract z

variable (V : Coeff G)
@[simp] theorem tensor_eval {U W : Type} [AddCommGroup U] [AddCommGroup W]
    (f : U →+ W) (x : U) (m : V.M) : extendT V f (x ⊗ₜ[ℤ] m) = f x ⊗ₜ[ℤ] m := by
  simp [extendT]

theorem tensor_rel {U W : Type} [AddCommGroup U] [AddCommGroup W]
    (a : G → U →+ U) (b : G → W →+ W) (f : U →+ W)
    (h : ∀ g x, f (a g x) = b g (f x)) :
    relations V a ≤ (relations V b).comap (extendT V f) := by
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨g,x,m,rfl⟩
  apply AddSubgroup.mem_comap.mpr
  apply AddSubgroup.subset_closure
  exact ⟨g, f x, m, by simp [balance,h]⟩

theorem faithful (π : G →* Q) (U : AddSubgroup (Chains (Basis Q G)))
    (h : ∀ g z, z ∈ U → act π g z ∈ U)
    (P : Chains (Basis Q G) →+ Chains (Basis Q G))
    (hp : ∀ g z, P (act π g z) = act π g (P z))
    (hu : ∀ z, P z ∈ U) (hi : ∀ z ∈ U, P z = z) : FaithfulCut V π U h := by
  apply le_antisymm
  · let f := P.codRestrict U hu
    have hf (g : G) (z : Chains (Basis Q G)) : f (act π g z) = cutAct π U h g (f z) :=
      Subtype.ext (hp g z)
    intro z hz
    have e : extendT V f (extendT V U.subtype z) = z := by
      clear hz
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp [hx,hy]
      | tmul x m =>
        have ex : f (U.subtype x) = x := Subtype.ext (hi x x.property)
        rw [tensor_eval,tensor_eval,ex]
    rw [← e]
    exact tensor_rel V _ _ f hf (show extendT V U.subtype z ∈ relations V (act π) from hz)
  · exact tensor_rel V _ _ _ (fun _ _ => rfl)

theorem stages (ι : K →* G) (π : G →* Q) (s : Q → G)
    (hs : ∀ q, π (s q) = q) (hk : ∀ g, π g = 1 ↔ ∃ k, ι k = g)
    (hm : ∀ g h x, translate π (g*h) x = translate π g (translate π h x)) :
    relations V (act π) = twoStage V ι π s := by
  have Krel (k : K) (x : Chains (Basis Q G)) (m : V.M) :
      balance V (act π) (ι k) x m =
        send (relabel id (relabel (ι k * ·) id)) x ⊗ₜ[ℤ] V.rho (ι k) m - x ⊗ₜ[ℤ] m := by
    simp [balance,act,translate,(hk (ι k)).mpr ⟨k,rfl⟩]; rfl
  have Qrel (q : Q) (x : Chains (Basis Q G)) (m : V.M) :
      balance V (act π) (s q) x m =
        send (relabel (q * ·) (relabel (s q * ·) id)) x ⊗ₜ[ℤ] V.rho (s q) m - x ⊗ₜ[ℤ] m := by
    simp [balance,act,translate,hs]
  apply le_antisymm
  · apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨g,x,m,rfl⟩
    let u := s (π g)
    obtain ⟨k,he⟩ := (hk (g*u⁻¹)).mp (by simp [u,hs])
    have hg : ι k * u = g := by rw [he]; simp
    have ha : act π (ι k) (act π u x) = act π g x := by
      have e : (act π (ι k)).comp (act π u) = act π g := by
        apply onGen
        intro y
        simp only [AddMonoidHom.comp_apply, act,send_gen,← hm,hg]
      exact DFunLike.congr_fun e x
    have h1 : balance V (act π) (ι k) (act π u x) (V.rho u m) ∈ twoStage V ι π s := by
      apply le_sup_left (a := AddSubgroup.closure _) (b := AddSubgroup.closure _)
      exact AddSubgroup.subset_closure ⟨k,_,_,Krel _ _ _⟩
    have h2 : balance V (act π) u x m ∈ twoStage V ι π s := by
      apply le_sup_right (a := AddSubgroup.closure _) (b := AddSubgroup.closure _)
      exact AddSubgroup.subset_closure ⟨π g,x,m,Qrel _ _ _⟩
    have e := (twoStage V ι π s).add_mem h1 h2
    simp only [balance,ha,← V.mul,hg,sub_add_sub_cancel] at e
    exact e
  · apply sup_le
    · apply (AddSubgroup.closure_le _).mpr
      rintro _ ⟨k,x,m,rfl⟩
      exact AddSubgroup.subset_closure ⟨ι k,x,m,(Krel k x m).symm⟩
    · apply (AddSubgroup.closure_le _).mpr
      rintro _ ⟨q,x,m,rfl⟩
      exact AddSubgroup.subset_closure ⟨s q,x,m,(Qrel q x m).symm⟩

omit [Group Q] in
theorem columns (n : ℕ) (k : ℤ) (N : AddSubgroup (Raw Q V)) :
    (induced V (doubleD Q G) (piece Q G) N).filt n k =
      N ⊔ AddSubgroup.closure
        {z | ∃ (x : Basis Q G) (m : V.M), degree x = n ∧ (col x : ℤ) ≤ k ∧ z = gen x ⊗ₜ[ℤ] m} := by
  simp only [induced]
  split
  · rename_i h
    symm
    apply sup_eq_left.mpr
    apply (AddSubgroup.closure_le _).mpr
    rintro z ⟨x,m,hn,hk,_⟩
    omega
  · rename_i h
    congr 1
    apply le_antisymm
    · rintro _ ⟨z,rfl⟩
      change extendT V _ z ∈ AddSubgroup.closure _
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => rw [map_add]; exact AddSubgroup.add_mem _ hx hy
      | tmul x m =>
        rw [tensor_eval]
        let t := (TensorProduct.mk ℤ (Chains (Basis Q G)) V.M).flip m
        apply move t.toAddMonoidHom _ x.property
        rintro y ⟨hy,hl⟩
        exact AddSubgroup.subset_closure ⟨y,m,hy,by omega,rfl⟩
    · apply (AddSubgroup.closure_le _).mpr
      rintro _ ⟨x,m,hn,hk,rfl⟩
      let y : piece Q G n k.toNat := ⟨gen x,basic x ⟨hn,by omega⟩⟩
      exact ⟨y ⊗ₜ[ℤ] m,tensor_eval V _ y m⟩

omit [Group Q] in
theorem stabilize (n : ℕ) (k r : ℤ) (N : AddSubgroup (Raw Q V))
    (hk : k < r) (hr : (n : ℤ) + 1 ≤ k+r-1) :
    (induced V (doubleD Q G) (piece Q G) N).terms n k r =
      (induced V (doubleD Q G) (piece Q G) N).graded n k := by
  have full (m l : ℕ) (h : m ≤ l) :
      piece Q G m l = spanZ (fun x => degree x = m) := by
    unfold piece
    congr 1
    funext x
    apply propext
    unfold degree
    omega
  simp only [Model.terms,Model.graded,Model.cy,induced,
    show k-r < 0 by omega, show k-1-(r-1) < 0 by omega,
    show ¬ k+r-1 < 0 by omega, show ¬ (n : ℤ)+1 < 0 by omega, ↓reduceIte]
  rw [full (n+1) (k+r-1).toNat (by omega),full (n+1) ((n : ℤ)+1).toNat (by omega)]

theorem eTwo (T : Model X) (v : T.Valid) (n : ℕ) (k : ℤ) :
    Nonempty (T.page n k 2 ≃+ T.iterated n k) := by
  obtain ⟨sq,dr,lo,mono,df,_⟩ := v
  let Z := T.cy n k 2
  let H := T.outerCycles n k
  let B := T.outerBoundaries n k
  have zh : Z ≤ H := by
    intro x hx
    refine ⟨⟨hx.1, ?_⟩, ?_⟩
    · exact mono (n-1) (k-2) (k-1) (by omega) hx.2
    · exact (show T.filt (n-1) (k-2) ≤ T.filt (n-1) (k-2) ⊔
        (T.filt n (k-1)).map T.diff from le_sup_left) hx.2
  let i : Z →+ H := Z.subtype.codRestrict H (fun x => zh x.property)
  let f := (QuotientAddGroup.mk' (B.comap H.subtype)).comp i
  have sur : Function.Surjective f := by
    intro a
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective _ a
    obtain ⟨u,hu,_,⟨y,hy,rfl⟩,he⟩ := AddSubgroup.mem_sup.mp
      (show T.diff x.val ∈ T.filt (n-1) (k-2) ⊔ (T.filt n (k-1)).map T.diff from x.property.2)
    have hz : x.val - y ∈ Z := by
      refine ⟨(T.filt n k).sub_mem x.property.1.1 (mono n (k-1) k (by omega) hy), ?_⟩
      change T.diff (x.val - y) ∈ T.filt (n-1) (k-2)
      rw [map_sub, ← he, add_sub_cancel_right]
      exact hu
    refine ⟨⟨_,hz⟩, ?_⟩
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    change x.val - y - x.val ∈ B
    rw [sub_right_comm,sub_self,zero_sub]
    exact (show T.filt n (k-1) ≤ B from le_sup_left) ((T.filt n (k-1)).neg_mem hy)
  have ker : (T.terms n k 2).2.comap Z.subtype = f.ker := by
    ext x
    rw [AddMonoidHom.mem_ker,show f x = QuotientAddGroup.mk' (B.comap H.subtype) (i x) from rfl,
      QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_zero_iff]
    change x.val ∈ T.cy n (k-1) (2-1) ⊔
      (T.filt n k ⊓ (T.rel ⊔ (T.filt (n+1) (k+2-1)).map T.diff)) ↔ x.val ∈ B
    rw [show k+2-1 = k+1 by omega,show (2:ℤ)-1=1 by decide]
    constructor
    · intro hx
      obtain ⟨u,hu,b,hb,e⟩ := AddSubgroup.mem_sup.mp hx
      obtain ⟨a,ha,_,⟨y,hy,rfl⟩,ey⟩ := AddSubgroup.mem_sup.mp hb.2
      have hv : y ∈ T.cy (n+1) (k+1) 1 := by
        refine ⟨hy,?_⟩
        change T.diff y ∈ T.filt (n+1-1) (k+1-1)
        rw [Nat.add_sub_cancel,add_sub_cancel_right,show T.diff y = b - a by rw [← ey]; abel]
        exact (T.filt n k).sub_mem hb.1 (lo n k ha)
      exact AddSubgroup.mem_sup.mpr ⟨u+a, (T.filt n (k-1)).add_mem hu.1 (lo _ _ ha),
        _,⟨y,hv,rfl⟩,by rw [add_assoc,ey,e]⟩
    · intro hx
      obtain ⟨u,hu,_,⟨y,hy,rfl⟩,e⟩ := AddSubgroup.mem_sup.mp hx
      have hv : T.diff y ∈ T.filt n k := by
        have h : T.diff y ∈ T.filt (n+1-1) (k+1-1) := hy.2
        simpa using h
      refine AddSubgroup.mem_sup.mpr ⟨u,⟨hu,?_⟩,_,⟨hv,?_⟩,e⟩
      · change T.diff u ∈ T.filt (n-1) (k-1-1)
        have h : T.diff x.val ∈ T.filt (n-1) (k-2) := x.property.2
        rw [← e,map_add,sq,add_zero] at h
        rwa [show k-1-1 = k-2 by omega]
      · exact AddSubgroup.mem_sup.mpr ⟨0,AddSubgroup.zero_mem _,_,⟨y,hy.1,rfl⟩,zero_add _⟩
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq ker).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective f sur)⟩

theorem valid (π : G →* Q) :
    (induced V (doubleD Q G) (piece Q G) (relations V (act π))).Valid := by
  obtain ⟨_,_,_,_,mon,full,_,_,sq,eqv,df,d0,_⟩ := freeResolution π
  let N := relations V (act π)
  let F := (induced V (doubleD Q G) (piece Q G) N).filt
  let D := extendT V (doubleD Q G)
  have dn : ∀ x ∈ N, D x ∈ N := fun _ h => tensor_rel V _ _ _ eqv h
  have lower (n : ℕ) (k : ℤ) : N ≤ F n k := by
    unfold F
    rw [columns]
    exact le_sup_left
  have bound (n : ℕ) (k : ℤ) (x : Raw Q V) (hx : x ∈ F n k) :
      D x ∈ (if n = 0 then N else F (n-1) k) := by
    have low : N ≤ (if n = 0 then N else F (n-1) k) := by split; exact le_rfl; exact lower _ _
    unfold F at hx
    rw [columns] at hx
    obtain ⟨a,ha,b,hb,rfl⟩ := AddSubgroup.mem_sup.mp hx
    rw [map_add]
    apply AddSubgroup.add_mem _ (low (dn a ha))
    have pushT (y : Basis Q G) (m : V.M) (hy : degree y = n) (hk : (col y : ℤ) ≤ k) :
        D (gen y ⊗ₜ[ℤ] m) ∈ (if n = 0 then N else F (n-1) k) := by
      unfold D
      rw [tensor_eval]
      have h : gen y ∈ piece Q G n k.toNat := basic _ ⟨hy,by omega⟩
      cases n with
      | zero =>
        have hz : gen y ∈ piece Q G 0 0 := by rw [full _ _ le_rfl]; exact basic y hy
        rw [d0 _ hz,TensorProduct.zero_tmul]
        exact AddSubgroup.zero_mem _
      | succ n =>
        have hm := df n k.toNat _ h
        simp only [Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,F,induced,
          show ¬k < 0 by omega]
        apply AddSubgroup.mem_sup.mpr
        exact ⟨0,AddSubgroup.zero_mem _,_,⟨(⟨_,hm⟩ : piece Q G n k.toNat) ⊗ₜ[ℤ] m,
          tensor_eval V _ _ _⟩,zero_add _⟩
    refine AddSubgroup.closure_induction (p := fun b _ =>
      D b ∈ (if n = 0 then N else F (n-1) k)) ?_ ?_ ?_ ?_ hb
    · rintro _ ⟨y,m,hy,hk,rfl⟩
      exact pushT y m hy hk
    · rw [map_zero]; exact AddSubgroup.zero_mem _
    · intro u v _ _ hu hv
      rw [map_add]
      exact AddSubgroup.add_mem _ hu hv
    · intro u _ hu
      rw [map_neg]
      exact AddSubgroup.neg_mem _ hu
  refine ⟨?_,dn,lower,?_,?_,?_⟩
  · intro x
    change D (D x) = 0
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [hx,hy]
    | tmul x m => simp [D,sq]
  · intro n k l h
    change F n k ≤ F n l
    unfold F
    rw [columns,columns]
    apply sup_le_sup_left
    apply AddSubgroup.closure_mono
    rintro _ ⟨x,m,hx,hk,rfl⟩
    exact ⟨x,m,hx,hk.trans h,rfl⟩
  · intro n k x hx
    have h := bound n k x hx
    split at h
    · exact lower _ _ h
    · exact h
  · intro k x hx
    exact bound 0 k x hx

theorem restrictedOk (ι : K →* G) (hi : Function.Injective ι) : Restricted ι := by
  refine ⟨?_,?_,square 0 (fun _ => rfl),gradedBar,?_,?_,?_⟩
  · intro k x h
    apply hi
    rw [map_one]
    cases x <;> simp [relabel] at h
    · exact h
    · exact h.1
  · intro k
    exact naturalD 0 _ _ (by simp)
  · intro x
    rw [barD,drop_d]; rfl
  · intro z
    refine ⟨inc 1 z, ?_, drop_inc _ _⟩
    refine byGen (P := fun y => inc (1 : G) y ∈ spanZ (fun t => col t = 0)) z (by simp) ?_ ?_ ?_
    · intro a b ha hb
      rw [map_add]; exact AddSubgroup.add_mem _ ha hb
    · intro k x hx
      rw [map_zsmul]; exact AddSubgroup.zsmul_mem _ hx _
    · intro b
      rw [← at_pt]
      exact basic _ rfl
  · intro n x hx hd he
    have ha : dropV x = 0 := by
      by_cases hn : n = 0
      · exact he hn
      apply same (f := dropV) (g := 0) _ hx
      intro t ht
      cases t with
      | pt a b => exact (hn ht.symm).elim
      | push a t => rw [at_push,drop_cone]; rfl
    refine ⟨cone 1 x, moveBasis (push 1) (fun t ht => by simp [col,ht]) hx, ?_⟩
    unfold barD at *
    rw [d_cone,hd,ha,map_zero,map_zero,sub_zero,sub_zero]

theorem formula (U W : Type) : doubleD U W = tensorBar U W := by
  have pair (x : Basis U W) : pairWord (lastB x) (front x) = x := by
    induction x <;> simp_all [pairWord, front, lastB]
  have pc (a : U) (b : Word W Unit) (z : Chains (Word U Unit)) :
      send (pairWord b) (cone a z) = cone a (send (pairWord b) z) := by
    have e : (send (pairWord b)).comp (cone a) = (cone a).comp (send (pairWord b)) := by
      apply onGen
      intro t
      simp [cone,pairWord]
    exact DFunLike.congr_fun e z
  have vc (a : U) (t : Word U Unit) (z : Chains (Word W Unit)) :
      send (fun b => pairWord b (push a t)) z = cone a (send (fun b => pairWord b t) z) := by
    have e : send (fun b : Word W Unit => pairWord b (push a t)) =
        (cone a).comp (send (fun b => pairWord b t)) := by
      apply onGen
      intro b
      simp [cone,pairWord]
    exact DFunLike.congr_fun e z
  have pe (a : U) (x : Basis U W) :
      send (pairWord (lastB x)) (inc a (dropV (gen (front x)))) = inc a (dropV (gen x)) := by
    cases x <;> simp [front,dropV,inc,pairWord,lastB]
  apply onGen
  intro x
  unfold tensorBar doubleD
  rw [eval_gen]
  induction x with
  | pt a b =>
    simp only [front,lastB,col,pow_zero,one_smul,at_pt,barD,d_inc,AddMonoidHom.zero_apply,
      map_zero,zero_add]
    rfl
  | push a t ih =>
    rw [at_push,d_cone,ih]
    simp only [lastB,front,col,barD,at_push,d_cone,map_sub,send_gen,pair,pc,pe,vc,
      map_add,map_zsmul,pow_succ,mul_neg_one,neg_smul]
    abel

omit [Group Q] in
theorem outside (n : ℕ) (k r : ℤ) (N : AddSubgroup (Raw Q V))
    (hk : k < 0 ∨ (n : ℤ) < k) :
    ∀ x : (induced V (doubleD Q G) (piece Q G) N).page n k r, x = 0 := by
  let T := induced V (doubleD Q G) (piece Q G) N
  have eq : T.filt n k = T.filt n (k-1) := by
    unfold T
    rw [columns,columns]
    congr 2
    ext z
    constructor
    · rintro ⟨x,m,hx,hl,rfl⟩
      unfold degree at hx
      exact ⟨x,m,hx,by omega,rfl⟩
    · rintro ⟨x,m,hx,hl,rfl⟩
      exact ⟨x,m,hx,by omega,rfl⟩
  intro x
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective
    ((T.terms n k r).2.comap (T.terms n k r).1.subtype) x
  apply (QuotientAddGroup.eq_zero_iff a).mpr
  change a.val ∈ (T.terms n k r).2
  have mem : a.val ∈ T.cy n k r := a.property
  have le : T.cy n (k-1) (r-1) ≤ (T.terms n k r).2 := le_sup_left
  apply le
  unfold Model.cy at *
  rw [eq,show k-r = k-1-(r-1) by omega] at mem
  exact mem

/-! ## Part B: the second page as H_p(Q; H_q(K; M)) -/

def first : Word A B → A
  | pt a _ => a
  | push a _ => a

theorem relabel_pairWord (f : A → A) (g : B → B) (b : B) (o : Word A Unit) :
    relabel f g (pairWord b o) = pairWord (g b) (relabel f id o) := by
  induction o <;> simp_all [relabel, pairWord]

theorem front_pairWord (b : B) (o : Word A Unit) : front (pairWord b o) = o := by
  induction o with
  | pt a u => cases u; rfl
  | push a t ih => simp [front, pairWord, ih]

theorem lastB_pairWord (b : B) (o : Word A Unit) : lastB (pairWord b o) = b := by
  induction o <;> simp_all [lastB, pairWord]

theorem col_pairWord (b : B) (o : Word A Unit) : col (pairWord b o) = col o := by
  induction o <;> simp_all [col, pairWord]

theorem col_relabel (f : A → A) (g : B → B) (w : Word A B) : col (relabel f g w) = col w := by
  induction w <;> simp_all [col, relabel]

theorem lastB_relabel (f : A → A) (g : B → B) (w : Word A B) :
    lastB (relabel f g w) = g (lastB w) := by
  induction w <;> simp_all [lastB, relabel]

theorem front_relabel (f : A → A) (g : B → B) (w : Word A B) :
    front (relabel f g w) = relabel f id (front w) := by
  induction w <;> simp_all [front, relabel]

theorem first_relabel (f : A → A) (g : B → B) (w : Word A B) :
    first (relabel f g w) = f (first w) := by
  cases w <;> simp [first, relabel]

theorem relabel_relabel (f f' : A → A) (g g' : B → B) (w : Word A B) :
    relabel f g (relabel f' g' w) = relabel (fun x => f (f' x)) (fun x => g (g' x)) w := by
  induction w <;> simp_all [relabel]

theorem relabel_idid (w : Word A B) : relabel (fun x => x) (fun x => x) w = w := by
  induction w <;> simp_all [relabel]

theorem pair_front (x : Word A B) : pairWord (lastB x) (front x) = x := by
  induction x <;> simp_all [pairWord, front, lastB]

theorem degree_pairWord {Q G : Type} (b : Word G Unit) (o : Word Q Unit) :
    degree (pairWord b o) = col o + col b := by
  simp [degree, col_pairWord, lastB_pairWord]

theorem send_send (f : B → C) (g : A → B) (z : Chains A) :
    send f (send g z) = send (fun x => f (g x)) z := by
  have h : (send f).comp (send g) = send (fun x => f (g x)) := onGen (by simp)
  exact DFunLike.congr_fun h z

theorem send_congr {f g : A → B} (h : ∀ x, f x = g x) : send f = send g := by
  rw [show f = g from funext h]

theorem tensor_ext {M P : Type} [AddCommGroup M] [AddCommGroup P]
    {f g : Chains A ⊗[ℤ] M →+ P}
    (h : ∀ a m, f (gen a ⊗ₜ[ℤ] m) = g (gen a ⊗ₜ[ℤ] m)) : f = g := by
  ext y
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul c m =>
    refine byGen (P := fun c => f (c ⊗ₜ[ℤ] m) = g (c ⊗ₜ[ℤ] m)) c (by simp) ?_ ?_ ?_
    · intro x y hx hy
      rw [TensorProduct.add_tmul, map_add, map_add, hx, hy]
    · intro k x hx
      rw [← TensorProduct.smul_tmul', map_zsmul, map_zsmul, hx]
    · exact fun a => h a m

theorem tensor_mem {M : Type} [AddCommGroup M] {U : AddSubgroup (Chains A ⊗[ℤ] M)}
    (h : ∀ a m, gen a ⊗ₜ[ℤ] m ∈ U) (y : Chains A ⊗[ℤ] M) : y ∈ U := by
  induction y using TensorProduct.induction_on with
  | zero => exact U.zero_mem
  | add x y hx hy => exact U.add_mem hx hy
  | tmul c m =>
    refine byGen (P := fun c => c ⊗ₜ[ℤ] m ∈ U) c (by simp [U.zero_mem]) ?_ ?_ ?_
    · intro x y hx hy
      rw [TensorProduct.add_tmul]; exact U.add_mem hx hy
    · intro k x hx
      rw [← TensorProduct.smul_tmul']; exact U.zsmul_mem hx k
    · exact fun a => h a m

/-! ### The inner complex -/

section Inner
variable (ι : K →* G)

abbrev Jc := Chains (Word G Unit) ⊗[ℤ] V.M
abbrev relK := (innerPres V ι).rel
abbrev degJ (q : ℕ) := (innerPres V ι).deg q
abbrev dJ : Jc V →+ Jc V := extendT V (barD G)

@[simp] theorem innerAct_tmul (g : G) (c : Chains (Word G Unit)) (m : V.M) :
    innerAct V g (c ⊗ₜ[ℤ] m) = send (relabel (g * ·) id) c ⊗ₜ[ℤ] V.rho g m := by
  simp [innerAct]

theorem innerAct_mul (g h : G) (y : Jc V) :
    innerAct V (g * h) y = innerAct V g (innerAct V h y) := by
  have e : innerAct V (g * h) = (innerAct V g).comp (innerAct V h) := by
    apply tensor_ext
    intro b m
    simp only [innerAct_tmul, AddMonoidHom.comp_apply, send_gen, relabel_relabel, V.mul]
    congr 3
    funext x; simp [mul_assoc]
  exact DFunLike.congr_fun e y

theorem innerAct_K (k : K) (y : Jc V) : innerAct V (ι k) y - y ∈ relK V ι := by
  let U : AddSubgroup (Jc V) := (relK V ι).comap (innerAct V (ι k) - AddMonoidHom.id _)
  have : y ∈ U := by
    apply tensor_mem
    intro b m
    show innerAct V (ι k) (gen b ⊗ₜ[ℤ] m) - gen b ⊗ₜ[ℤ] m ∈ relK V ι
    rw [innerAct_tmul]
    exact AddSubgroup.subset_closure ⟨k, gen b, m, rfl⟩
  exact this

theorem innerAct_triv (π : G →* Q) (hk : ∀ g, π g = 1 ↔ ∃ k, ι k = g) {g : G} (hg : π g = 1)
    (y : Jc V) : innerAct V g y - y ∈ relK V ι := by
  obtain ⟨k, rfl⟩ := (hk g).mp hg
  exact innerAct_K V ι k y

theorem innerAct_eq (π : G →* Q) (hk : ∀ g, π g = 1 ↔ ∃ k, ι k = g) {g h : G} (hg : π g = π h)
    (y : Jc V) : innerAct V g y - innerAct V h y ∈ relK V ι := by
  have e : g = (g * h⁻¹) * h := (inv_mul_cancel_right g h).symm
  have h1 : π (g * h⁻¹) = 1 := by simp [hg]
  rw [e, innerAct_mul]
  exact innerAct_triv V ι π hk h1 _

theorem innerAct_rel (π : G →* Q) (hk : ∀ g, π g = 1 ↔ ∃ k, ι k = g) (g : G) {y : Jc V}
    (hy : y ∈ relK V ι) : innerAct V g y ∈ relK V ι := by
  refine AddSubgroup.closure_induction (p := fun y _ => innerAct V g y ∈ relK V ι) ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨k, x, m, rfl⟩
    have e : send (relabel (ι k * ·) id) x ⊗ₜ[ℤ] V.rho (ι k) m - x ⊗ₜ[ℤ] m =
        innerAct V (ι k) (x ⊗ₜ[ℤ] m) - x ⊗ₜ[ℤ] m := by rw [innerAct_tmul]
    rw [e, map_sub, ← innerAct_mul]
    have h1 : π (g * ι k) = π g := by
      have : π (ι k) = 1 := (hk (ι k)).mpr ⟨k, rfl⟩
      simp [this]
    have e2 : g * ι k = (g * ι k * g⁻¹) * g := (inv_mul_cancel_right _ g).symm
    have h2 : π (g * ι k * g⁻¹) = 1 := by simp [h1]
    rw [e2, innerAct_mul]
    exact innerAct_triv V ι π hk h2 _
  · simp
  · intro a b _ _ ha hb; rw [map_add]; exact AddSubgroup.add_mem _ ha hb
  · intro a _ ha; rw [map_neg]; exact AddSubgroup.neg_mem _ ha

theorem innerAct_deg (g : G) {q : ℕ} {y : Jc V} (hy : y ∈ degJ V ι q) :
    innerAct V g y ∈ degJ V ι q := by
  refine AddSubgroup.closure_induction (p := fun y _ => innerAct V g y ∈ degJ V ι q) ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨b, m, hb, rfl⟩
    rw [innerAct_tmul, send_gen]
    exact AddSubgroup.subset_closure ⟨_, _, by rw [col_relabel]; exact hb, rfl⟩
  · simp
  · intro a b _ _ ha hb; rw [map_add]; exact AddSubgroup.add_mem _ ha hb
  · intro a _ ha; rw [map_neg]; exact AddSubgroup.neg_mem _ ha

theorem dJ_innerAct (g : G) (y : Jc V) : dJ V (innerAct V g y) = innerAct V g (dJ V y) := by
  have e : (dJ V).comp (innerAct V g) = (innerAct V g).comp (dJ V) := by
    apply tensor_ext
    intro b m
    simp only [AddMonoidHom.comp_apply, innerAct_tmul, dJ, tensor_eval]
    rw [show barD G (send (relabel (g * ·) id) (gen b)) = send (relabel (g * ·) id) (barD G (gen b))
      from naturalD 0 _ _ (by simp) _]
  exact DFunLike.congr_fun e y

theorem dJ_dJ (y : Jc V) : dJ V (dJ V y) = 0 := by
  have e : (dJ V).comp (dJ V) = 0 := by
    apply tensor_ext
    intro b m
    simp [dJ, barD, square 0 (fun _ => rfl)]
  exact DFunLike.congr_fun e y

theorem dJ_rel {y : Jc V} (hy : y ∈ relK V ι) : dJ V y ∈ relK V ι := by
  refine AddSubgroup.closure_induction (p := fun y _ => dJ V y ∈ relK V ι) ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨k, x, m, rfl⟩
    have e : send (relabel (ι k * ·) id) x ⊗ₜ[ℤ] V.rho (ι k) m - x ⊗ₜ[ℤ] m =
        innerAct V (ι k) (x ⊗ₜ[ℤ] m) - x ⊗ₜ[ℤ] m := by rw [innerAct_tmul]
    rw [e, map_sub, dJ_innerAct]
    exact innerAct_K V ι k _
  · simp
  · intro a b _ _ ha hb; rw [map_add]; exact AddSubgroup.add_mem _ ha hb
  · intro a _ ha; rw [map_neg]; exact AddSubgroup.neg_mem _ ha

theorem dJ_deg {q : ℕ} {y : Jc V} (hy : y ∈ degJ V ι (q+1)) : dJ V y ∈ degJ V ι q := by
  refine AddSubgroup.closure_induction (p := fun y _ => dJ V y ∈ degJ V ι q) ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨b, m, hb, rfl⟩
    rw [dJ, tensor_eval]
    let t := ((TensorProduct.mk ℤ (Chains (Word G Unit)) V.M).flip m).toAddMonoidHom
    apply move t _ (gradedBar b)
    intro y hy
    exact AddSubgroup.subset_closure ⟨y, m, by omega, rfl⟩
  · simp
  · intro a b _ _ ha hb; rw [map_add]; exact AddSubgroup.add_mem _ ha hb
  · intro a _ ha; rw [map_neg]; exact AddSubgroup.neg_mem _ ha

abbrev Zc (q : ℕ) := (innerPres V ι).cycles q
abbrev Bc (q : ℕ) := (innerPres V ι).bounds q

theorem cyc_act (π : G →* Q) (hk : ∀ g, π g = 1 ↔ ∃ k, ι k = g) (g : G) {q : ℕ} {y : Jc V}
    (hy : y ∈ Zc V ι q) : innerAct V g y ∈ Zc V ι q :=
  ⟨innerAct_deg V ι g hy.1, by
    show dJ V (innerAct V g y) ∈ relK V ι
    rw [dJ_innerAct]; exact innerAct_rel V ι π hk g hy.2⟩

theorem bd_act (π : G →* Q) (hk : ∀ g, π g = 1 ↔ ∃ k, ι k = g) (g : G) {q : ℕ} {y : Jc V}
    (hy : y ∈ Bc V ι q) : innerAct V g y ∈ Bc V ι q := by
  refine ⟨innerAct_deg V ι g hy.1, ?_⟩
  obtain ⟨r, hr, _, ⟨x, hx, rfl⟩, e⟩ := AddSubgroup.mem_sup.mp hy.2
  rw [← e, map_add]
  refine AddSubgroup.add_mem _ (le_sup_left (a := relK V ι) (innerAct_rel V ι π hk g hr))
    (le_sup_right (a := relK V ι) ⟨innerAct V g x, innerAct_deg V ι g hx, ?_⟩)
  show dJ V (innerAct V g x) = _
  rw [dJ_innerAct]; rfl

theorem bd_of_rel {q : ℕ} {y : Jc V} (h1 : y ∈ degJ V ι q) (h2 : y ∈ relK V ι) :
    y ∈ Bc V ι q := ⟨h1, le_sup_left (a := relK V ι) h2⟩

theorem bd_of_d {q : ℕ} {x : Jc V} (hx : x ∈ degJ V ι (q+1)) : dJ V x ∈ Bc V ι q :=
  ⟨dJ_deg V ι hx, le_sup_right (a := relK V ι) ⟨x, hx, rfl⟩⟩

theorem cyc_of_d {q : ℕ} {x : Jc V} (hx : x ∈ degJ V ι (q+1)) : dJ V x ∈ Zc V ι q :=
  ⟨dJ_deg V ι hx, by
    show dJ V (dJ V x) ∈ relK V ι
    rw [dJ_dJ]; exact AddSubgroup.zero_mem _⟩

def actZ (π : G →* Q) (hk : ∀ g, π g = 1 ↔ ∃ k, ι k = g) (q : ℕ) (g : G) :
    Zc V ι q →+ Zc V ι q :=
  ((innerAct V g).comp (Zc V ι q).subtype).codRestrict _ (fun z => cyc_act V ι π hk g z.property)

@[simp] theorem actZ_val (π : G →* Q) (hk : ∀ g, π g = 1 ↔ ∃ k, ι k = g) (q : ℕ) (g : G)
    (z : Zc V ι q) : (actZ V ι π hk q g z).val = innerAct V g z.val := rfl

theorem mk_eq_of_rel {q : ℕ} (z z' : Zc V ι q) (h : z.val - z'.val ∈ relK V ι) :
    (QuotientAddGroup.mk z : (innerPres V ι).H q) = QuotientAddGroup.mk z' := by
  apply (QuotientAddGroup.eq_iff_sub_mem).mpr
  show (z - z').val ∈ Bc V ι q
  exact bd_of_rel V ι ((degJ V ι q).sub_mem z.property.1 z'.property.1) h

def innerRho (π : G →* Q) (hk : ∀ g, π g = 1 ↔ ∃ k, ι k = g) (q : ℕ) (g : G) :
    (innerPres V ι).H q →+ (innerPres V ι).H q :=
  QuotientAddGroup.map _ _ (actZ V ι π hk q g) (by
    intro z hz
    exact bd_act V ι π hk g hz)

theorem innerRho_mk (π : G →* Q) (hk : ∀ g, π g = 1 ↔ ∃ k, ι k = g) (q : ℕ) (g : G)
    (z : Zc V ι q) :
    innerRho V ι π hk q g (QuotientAddGroup.mk z) = QuotientAddGroup.mk (actZ V ι π hk q g z) :=
  rfl

/-- H_q(K; M) as a Q-module through the lifts. -/
abbrev innerCoeff (π : G →* Q) (hk : ∀ g, π g = 1 ↔ ∃ k, ι k = g) (s : Q → G)
    (hs : ∀ a, π (s a) = a) (q : ℕ) : Coeff Q where
  M := (innerPres V ι).H q
  group := inferInstance
  rho a := innerRho V ι π hk q (s a)
  one := by
    intro h
    induction h using QuotientAddGroup.induction_on with
    | H z =>
      rw [innerRho_mk]
      apply mk_eq_of_rel
      exact innerAct_triv V ι π hk (by rw [hs]) _
  mul := by
    intro a b h
    induction h using QuotientAddGroup.induction_on with
    | H z =>
      rw [innerRho_mk, innerRho_mk, innerRho_mk]
      apply mk_eq_of_rel
      simp only [actZ_val]
      rw [← innerAct_mul]
      exact innerAct_eq V ι π hk (by simp [hs]) _

end Inner

/-! ### Chains over outer simplices -/

section Theta

def Θ (o : Word Q Unit) : Jc V →+ Raw Q V := extendT V (send (fun b => pairWord b o))
def ΘL : Chains (Word Q Unit) →+ (Jc V →+ Raw Q V) := lin (fun o => Θ V o)
def ΘJ : (Word Q Unit →₀ Jc V) →+ Raw Q V := Finsupp.liftAddHom (fun o => Θ V o)

@[simp] theorem Θ_gen (o : Word Q Unit) (b : Word G Unit) (m : V.M) :
    Θ V o (gen b ⊗ₜ[ℤ] m) = gen (pairWord b o) ⊗ₜ[ℤ] m := by
  simp [Θ]

@[simp] theorem ΘJ_single (o : Word Q Unit) (y : Jc V) :
    ΘJ V (Finsupp.single o y) = Θ V o y := by
  simp [ΘJ]

theorem ΘL_gen (e : Chains (Word Q Unit)) (b : Word G Unit) (m : V.M) :
    ΘL V e (gen b ⊗ₜ[ℤ] m) = send (pairWord b) e ⊗ₜ[ℤ] m := by
  refine byGen (P := fun e => ΘL V e (gen b ⊗ₜ[ℤ] m) = send (pairWord b) e ⊗ₜ[ℤ] m) e
    (by simp) ?_ ?_ ?_
  · intro x y hx hy
    rw [map_add, AddMonoidHom.add_apply, hx, hy, map_add, TensorProduct.add_tmul]
  · intro k x hx
    rw [map_zsmul, AddMonoidHom.smul_apply, hx, map_zsmul, TensorProduct.smul_tmul']
  · intro o
    simp [ΘL]

theorem ΘL_gen' (o : Word Q Unit) : ΘL V (gen o) = Θ V o := by simp [ΘL]

def ΩJ : Raw Q V →+ (Word Q Unit →₀ Jc V) :=
  TensorProduct.liftAddHom (lin fun x : Basis Q G => (Finsupp.singleAddHom (front x)).comp
    (TensorProduct.mk ℤ (Chains (Word G Unit)) V.M (gen (lastB x))).toAddMonoidHom)
    (by intro r c m; simp only [map_zsmul]; rfl)

@[simp] theorem ΩJ_gen (x : Basis Q G) (m : V.M) :
    ΩJ V (gen x ⊗ₜ[ℤ] m) = Finsupp.single (front x) (gen (lastB x) ⊗ₜ[ℤ] m) := by
  simp [ΩJ]

theorem ΘJ_ΩJ (y : Raw Q V) : ΘJ V (ΩJ V y) = y := by
  have e : (ΘJ (Q := Q) V).comp (ΩJ V) = AddMonoidHom.id _ := by
    apply tensor_ext
    intro x m
    simp [pair_front]
  exact DFunLike.congr_fun e y

theorem ΩJ_ΘJ (f : Word Q Unit →₀ Jc V) : ΩJ V (ΘJ V f) = f := by
  have e : (ΩJ V).comp (ΘJ (Q := Q) V) = AddMonoidHom.id _ := by
    apply Finsupp.addHom_ext
    intro o y
    have e2 : (ΩJ V).comp (Θ V o) = Finsupp.singleAddHom o := by
      apply tensor_ext
      intro b m
      simp [front_pairWord, lastB_pairWord]
    simpa using DFunLike.congr_fun e2 y
  exact DFunLike.congr_fun e f

theorem finsupp_mem {α M : Type} [AddCommGroup M] {U : AddSubgroup (α →₀ M)}
    (h : ∀ a m, Finsupp.single a m ∈ U) (f : α →₀ M) : f ∈ U := by
  induction f using Finsupp.induction_linear with
  | zero => exact U.zero_mem
  | add f g hf hg => exact U.add_mem hf hg
  | single a m => exact h a m

/-! ### Normalizing the first outer vertex -/

def nrm (o : Word Q Unit) : Word Q Unit := relabel ((first o)⁻¹ * ·) id o
def gq (s : Q → G) (o : Word Q Unit) : G := s (first o)⁻¹

theorem relabel_triv (f : A → A) (hf : ∀ x, f x = x) (w : Word A Unit) : relabel f id w = w := by
  induction w <;> simp_all [relabel]

theorem col_nrm (o : Word Q Unit) : col (nrm o) = col o := col_relabel _ _ _

theorem first_nrm (o : Word Q Unit) : first (nrm o) = 1 := by
  simp [nrm, first_relabel]

theorem nrm_nrm (o : Word Q Unit) : nrm (nrm o) = nrm o := by
  conv_lhs => rw [nrm, first_nrm]
  exact relabel_triv _ (fun x => by simp) _

theorem nrm_translate (a : Q) (o : Word Q Unit) : nrm (relabel (a * ·) id o) = nrm o := by
  simp only [nrm, first_relabel, relabel_relabel]
  congr 1
  funext x
  simp [mul_assoc]

def NJ (s : Q → G) : (Word Q Unit →₀ Jc V) →+ (Word Q Unit →₀ Jc V) :=
  Finsupp.liftAddHom (fun o => (Finsupp.singleAddHom (nrm o)).comp (innerAct V (gq s o)))

def VJ : (Word Q Unit →₀ Jc V) →+ (Word Q Unit →₀ Jc V) :=
  Finsupp.liftAddHom (fun o : Word Q Unit =>
    (Finsupp.singleAddHom o).comp (((-1 : ℤ) ^ col o) • dJ V))

@[simp] theorem NJ_single (s : Q → G) (o : Word Q Unit) (y : Jc V) :
    NJ V s (Finsupp.single o y) = Finsupp.single (nrm o) (innerAct V (gq s o) y) := by
  simp [NJ]

@[simp] theorem VJ_single (o : Word Q Unit) (y : Jc V) :
    VJ V (Finsupp.single o y) = Finsupp.single o (((-1 : ℤ) ^ col o) • dJ V y) := by
  simp [VJ]

theorem VJ_apply (f : Word Q Unit →₀ Jc V) (o : Word Q Unit) :
    VJ V f o = ((-1 : ℤ) ^ col o) • dJ V (f o) := by
  classical
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single a y =>
    rw [VJ_single]
    by_cases h : a = o
    · subst h; simp
    · simp [Finsupp.single_apply, h]

theorem VJ_NJ (s : Q → G) (f : Word Q Unit →₀ Jc V) : NJ V s (VJ V f) = VJ V (NJ V s f) := by
  have e : (NJ V s).comp (VJ V) = (VJ V).comp (NJ V s) := by
    apply Finsupp.addHom_ext
    intro o y
    simp [col_nrm, map_zsmul, dJ_innerAct]
  exact DFunLike.congr_fun e f

theorem balΘ (π : G →* Q) (g : G) (o : Word Q Unit) (y : Jc V) :
    Θ V (relabel (π g * ·) id o) (innerAct V g y) - Θ V o y ∈ relations V (act π) := by
  let U := (relations V (act π)).comap
    ((Θ V (relabel (π g * ·) id o)).comp (innerAct V g) - Θ V o)
  have : y ∈ U := by
    apply tensor_mem
    intro b m
    show Θ V _ (innerAct V g (gen b ⊗ₜ[ℤ] m)) - Θ V o (gen b ⊗ₜ[ℤ] m) ∈ relations V (act π)
    rw [innerAct_tmul, send_gen, Θ_gen, Θ_gen]
    apply AddSubgroup.subset_closure
    refine ⟨g, gen (pairWord b o), m, ?_⟩
    simp [balance, act, translate, relabel_pairWord]
  exact this

theorem ΘJ_NJ (π : G →* Q) (s : Q → G) (hs : ∀ a, π (s a) = a) (f : Word Q Unit →₀ Jc V) :
    ΘJ V (NJ V s f) - ΘJ V f ∈ relations V (act π) := by
  let U := (relations V (act π)).comap ((ΘJ (Q := Q) V).comp (NJ V s) - ΘJ V)
  have : f ∈ U := by
    apply finsupp_mem
    intro o y
    show ΘJ V (NJ V s (Finsupp.single o y)) - ΘJ V (Finsupp.single o y) ∈ relations V (act π)
    rw [NJ_single, ΘJ_single, ΘJ_single]
    have e : nrm o = relabel (π (gq s o) * ·) id o := by simp [nrm, gq, hs]
    rw [e]
    exact balΘ V π _ o y
  exact this

theorem ΛN (ι : K →* G) (π : G →* Q) (hk : ∀ g, π g = 1 ↔ ∃ k, ι k = g) (s : Q → G)
    (hs : ∀ a, π (s a) = a) {c : Raw Q V} (hc : c ∈ relations V (act π)) (o : Word Q Unit) :
    NJ V s (ΩJ V c) o ∈ relK V ι := by
  classical
  refine AddSubgroup.closure_induction (p := fun c _ => NJ V s (ΩJ V c) o ∈ relK V ι)
    ?_ ?_ ?_ ?_ hc
  · rintro _ ⟨g, x, m, rfl⟩
    let tm : V.M → Chains (Basis Q G) →+ Raw Q V := fun m =>
      ((TensorProduct.mk ℤ (Chains (Basis Q G)) V.M).flip m).toAddMonoidHom
    let F : Chains (Basis Q G) →+ (Word Q Unit →₀ Jc V) :=
      (NJ V s).comp ((ΩJ V).comp ((tm (V.rho g m)).comp (act π g) - tm m))
    have hF : NJ V s (ΩJ V (balance V (act π) g x m)) = F x := by
      simp [F, tm, balance]
    rw [hF]
    refine byGen (P := fun x => F x o ∈ relK V ι) x (by simp) ?_ ?_ ?_
    · intro a b ha hb
      rw [map_add, Finsupp.add_apply]; exact AddSubgroup.add_mem _ ha hb
    · intro k a ha
      rw [map_zsmul]; exact (show (k • F a) o = k • F a o from rfl) ▸ AddSubgroup.zsmul_mem _ ha k
    · intro y
      have e1 : front (translate π g y) = relabel (π g * ·) id (front y) := by
        simp [translate, front_relabel]
      have e2 : lastB (translate π g y) = relabel (g * ·) id (lastB y) := by
        simp [translate, lastB_relabel]
      simp only [F, tm, AddMonoidHom.comp_apply, AddMonoidHom.sub_apply, act, send_gen,
        LinearMap.toAddMonoidHom_coe, LinearMap.flip_apply, TensorProduct.mk_apply, map_sub,
        ΩJ_gen, e1, e2]
      rw [show gen (relabel (g * ·) id (lastB y)) ⊗ₜ[ℤ] V.rho g m =
        innerAct V g (gen (lastB y) ⊗ₜ[ℤ] m) by rw [innerAct_tmul, send_gen],
        NJ_single, NJ_single, nrm_translate, ← innerAct_mul, ← Finsupp.single_sub,
        Finsupp.single_apply]
      split
      · apply innerAct_eq V ι π hk
        simp only [gq, map_mul, hs, first_relabel]
        rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
      · exact AddSubgroup.zero_mem _
  · simp
  · intro a b _ _ ha hb
    rw [map_add, map_add, Finsupp.add_apply]; exact AddSubgroup.add_mem _ ha hb
  · intro a _ ha
    rw [map_neg, map_neg, Finsupp.neg_apply]; exact AddSubgroup.neg_mem _ ha

theorem ΛNN (ι : K →* G) (π : G →* Q) (hk : ∀ g, π g = 1 ↔ ∃ k, ι k = g) (s : Q → G)
    (hs : ∀ a, π (s a) = a) (f : Word Q Unit →₀ Jc V) (o : Word Q Unit) :
    NJ V s (NJ V s f) o - NJ V s f o ∈ relK V ι := by
  classical
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, map_add, Finsupp.add_apply, Finsupp.add_apply, add_sub_add_comm]
    exact AddSubgroup.add_mem _ hf hg
  | single a y =>
    rw [NJ_single, NJ_single, nrm_nrm, ← innerAct_mul, ← Finsupp.sub_apply, ← Finsupp.single_sub,
      Finsupp.single_apply]
    split
    · apply innerAct_eq V ι π hk
      simp [gq, hs, first_nrm]
    · exact AddSubgroup.zero_mem _

/-! ### Horizontal and vertical parts of the differential -/

def dh (Q G : Type) : Chains (Basis Q G) →+ Chains (Basis Q G) :=
  lin fun x => send (pairWord (lastB x)) (barD Q (gen (front x)))
def dv (Q G : Type) : Chains (Basis Q G) →+ Chains (Basis Q G) :=
  lin fun x => ((-1 : ℤ) ^ col x) • send (fun b => pairWord b (front x)) (barD G (gen (lastB x)))

theorem dsplit (Q G : Type) : doubleD Q G = dh Q G + dv Q G := by
  rw [formula]; apply onGen; intro x; simp [tensorBar, dh, dv]

abbrev Dh : Raw Q V →+ Raw Q V := extendT V (dh Q G)
abbrev Dv : Raw Q V →+ Raw Q V := extendT V (dv Q G)

theorem DD_split (y : Raw Q V) : extendT V (doubleD Q G) y = Dh V y + Dv V y := by
  have e : extendT V (doubleD Q G) = Dh V + Dv V := by
    apply tensor_ext
    intro x m
    simp [dsplit, TensorProduct.add_tmul]
  rw [e]; rfl

theorem Dh_Θ (o : Word Q Unit) (y : Jc V) : Dh V (Θ V o y) = ΘL V (barD Q (gen o)) y := by
  have e : (Dh V).comp (Θ V o) = ΘL V (barD Q (gen o)) := by
    apply tensor_ext
    intro b m
    simp [dh, ΘL_gen, front_pairWord, lastB_pairWord]
  exact DFunLike.congr_fun e y

theorem Dv_Θ (o : Word Q Unit) (y : Jc V) :
    Dv V (Θ V o y) = ((-1 : ℤ) ^ col o) • Θ V o (dJ V y) := by
  have e : (Dv V).comp (Θ V o) = ((-1 : ℤ) ^ col o) • (Θ V o).comp (dJ V) := by
    apply tensor_ext
    intro b m
    simp [dv, front_pairWord, lastB_pairWord, col_pairWord, Θ, TensorProduct.smul_tmul']
  exact DFunLike.congr_fun e y

theorem Dv_ΘJ (f : Word Q Unit →₀ Jc V) : Dv V (ΘJ V f) = ΘJ V (VJ V f) := by
  have e : (Dv (Q := Q) V).comp (ΘJ V) = (ΘJ V).comp (VJ V) := by
    apply Finsupp.addHom_ext
    intro o y
    simp [Dv_Θ]
  exact DFunLike.congr_fun e f

end Theta

/-! ### Spans of basis elements and projections -/

section Proj

def SpE (P : Basis Q G → Prop) : AddSubgroup (Raw Q V) :=
  AddSubgroup.closure {z | ∃ (x : Basis Q G) (m : V.M), P x ∧ z = gen x ⊗ₜ[ℤ] m}

def pj (P : Basis Q G → Prop) : Chains (Basis Q G) →+ Chains (Basis Q G) := by
  classical exact lin fun x => if P x then gen x else 0

theorem pj_pos {P : Basis Q G → Prop} {x : Basis Q G} (h : P x) : pj P (gen x) = gen x := by
  simp [pj, h]

theorem pj_neg {P : Basis Q G → Prop} {x : Basis Q G} (h : ¬ P x) : pj P (gen x) = 0 := by
  simp [pj, h]

abbrev Pj (P : Basis Q G → Prop) : Raw Q V →+ Raw Q V := extendT V (pj P)

variable {V} in
theorem SpE_gen {P : Basis Q G → Prop} {x : Basis Q G} (h : P x) (m : V.M) :
    gen x ⊗ₜ[ℤ] m ∈ SpE V P := AddSubgroup.subset_closure ⟨x, m, h, rfl⟩

theorem SpE_mono {P P' : Basis Q G → Prop} (h : ∀ x, P x → P' x) : SpE V P ≤ SpE V P' :=
  AddSubgroup.closure_mono (by rintro _ ⟨x, m, hx, rfl⟩; exact ⟨x, m, h x hx, rfl⟩)

theorem SpE_ind {P : Basis Q G → Prop} {p : Raw Q V → Prop} (h0 : p 0)
    (ha : ∀ a b, p a → p b → p (a+b)) (hn : ∀ a, p a → p (-a))
    (hg : ∀ x m, P x → p (gen x ⊗ₜ[ℤ] m)) {z : Raw Q V} (hz : z ∈ SpE V P) : p z :=
  AddSubgroup.closure_induction (p := fun z _ => p z)
    (by rintro _ ⟨x, m, hx, rfl⟩; exact hg x m hx) h0 (fun a b _ _ => ha a b) (fun a _ => hn a) hz

theorem Pj_fix {P : Basis Q G → Prop} {z : Raw Q V} (hz : z ∈ SpE V P) : Pj V P z = z := by
  refine SpE_ind V (p := fun z => Pj V P z = z) (by simp) ?_ ?_ ?_ hz
  · intro a b ha hb; rw [map_add, ha, hb]
  · intro a ha; rw [map_neg, ha]
  · intro x m hx; simp [pj_pos hx]

theorem Pj_kill {P P' : Basis Q G → Prop} (h : ∀ x, P x → P' x → False) {z : Raw Q V}
    (hz : z ∈ SpE V P') : Pj V P z = 0 := by
  refine SpE_ind V (p := fun z => Pj V P z = 0) (by simp) ?_ ?_ ?_ hz
  · intro a b ha hb; rw [map_add, ha, hb, add_zero]
  · intro a ha; rw [map_neg, ha, neg_zero]
  · intro x m hx; simp [pj_neg (fun hp => h x hp hx)]

theorem Pj_mem (P : Basis Q G → Prop) (z : Raw Q V) : Pj V P z ∈ SpE V P := by
  have : z ∈ (SpE V P).comap (Pj V P) := by
    apply tensor_mem
    intro x m
    show Pj V P (gen x ⊗ₜ[ℤ] m) ∈ SpE V P
    by_cases h : P x
    · simp [pj_pos h]; exact SpE_gen h m
    · simp [pj_neg h]
  exact this

theorem Pj_sub {P P' : Basis Q G → Prop} {z : Raw Q V} (hz : z ∈ SpE V P') :
    z - Pj V P z ∈ SpE V (fun x => P' x ∧ ¬ P x) := by
  refine SpE_ind V (p := fun z => z - Pj V P z ∈ SpE V (fun x => P' x ∧ ¬ P x))
    (by simp) ?_ ?_ ?_ hz
  · intro a b ha hb
    rw [map_add, add_sub_add_comm]; exact AddSubgroup.add_mem _ ha hb
  · intro a ha
    rw [map_neg, neg_sub_neg, ← neg_sub]; exact AddSubgroup.neg_mem _ ha
  · intro x m hx
    by_cases h : P x
    · simp [pj_pos h]
    · simp [pj_neg h]; exact SpE_gen ⟨hx, h⟩ m

theorem pj_act (π : G →* Q) {P : Basis Q G → Prop} (hP : ∀ g x, P (translate π g x) ↔ P x)
    (g : G) (c : Chains (Basis Q G)) : pj P (act π g c) = act π g (pj P c) := by
  have e : (pj P).comp (act π g) = (act π g).comp (pj P) := by
    apply onGen
    intro y
    by_cases h : P y
    · simp [act, pj_pos h, pj_pos ((hP g y).mpr h)]
    · simp [act, pj_neg h, pj_neg (fun h' => h ((hP g y).mp h'))]
  exact DFunLike.congr_fun e c

theorem Pj_rel (π : G →* Q) {P : Basis Q G → Prop} (hP : ∀ g x, P (translate π g x) ↔ P x)
    {z : Raw Q V} (hz : z ∈ relations V (act π)) : Pj V P z ∈ relations V (act π) := by
  refine AddSubgroup.closure_induction (p := fun z _ => Pj V P z ∈ relations V (act π))
    ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨g, c, m, rfl⟩
    apply AddSubgroup.subset_closure
    refine ⟨g, pj P c, m, ?_⟩
    simp [balance, pj_act π hP]
  · simp
  · intro a b _ _ ha hb; rw [map_add]; exact AddSubgroup.add_mem _ ha hb
  · intro a _ ha; rw [map_neg]; exact AddSubgroup.neg_mem _ ha

theorem inv_R (π : G →* Q) (R : ℕ → ℕ → Prop) :
    ∀ g x, R (degree (translate π g x)) (col (translate π g x)) ↔ R (degree x) (col x) := by
  intro g x
  rw [(gen_action π g x).1, (gen_action π g x).2]

/-- The filtration, by its preimage in the raw tensor product. -/
abbrev FL (π : G →* Q) (n : ℕ) (k : ℤ) : AddSubgroup (Raw Q V) :=
  relations V (act π) ⊔ SpE V (fun x => degree x = n ∧ (col x : ℤ) ≤ k)

theorem filt_eq (π : G →* Q) (n : ℕ) (k : ℤ) :
    (induced V (doubleD Q G) (piece Q G) (relations V (act π))).filt n k = FL V π n k := by
  rw [columns]
  congr 2
  ext z
  simp only [Set.mem_setOf_eq, and_assoc]

theorem rel_FL (π : G →* Q) (n : ℕ) (k : ℤ) : relations V (act π) ≤ FL V π n k := le_sup_left

theorem SpE_FL (π : G →* Q) {P : Basis Q G → Prop} {n : ℕ} {k : ℤ}
    (h : ∀ x, P x → degree x = n ∧ (col x : ℤ) ≤ k) : SpE V P ≤ FL V π n k :=
  le_trans (SpE_mono V h) le_sup_right

theorem proj_FL (π : G →* Q) (R : ℕ → ℕ → Prop) {n : ℕ} {k : ℤ}
    (h : ∀ x : Basis Q G, R (degree x) (col x) → degree x = n → (col x : ℤ) ≤ k → False)
    {z : Raw Q V} (hz : z ∈ FL V π n k) :
    Pj V (fun x => R (degree x) (col x)) z ∈ relations V (act π) := by
  obtain ⟨r, hr, t, ht, rfl⟩ := AddSubgroup.mem_sup.mp hz
  rw [map_add, Pj_kill V (fun x hp hq => h x hp hq.1 hq.2) ht, add_zero]
  exact Pj_rel V π (inv_R π R) hr

theorem split_FL (π : G →* Q) (R : ℕ → ℕ → Prop) {n : ℕ} {k k' : ℤ}
    (h : ∀ x : Basis Q G, degree x = n → (col x : ℤ) ≤ k → ¬ R (degree x) (col x) →
      (col x : ℤ) ≤ k')
    {z : Raw Q V} (hz : z ∈ FL V π n k) :
    z - Pj V (fun x => R (degree x) (col x)) z ∈ FL V π n k' := by
  obtain ⟨r, hr, t, ht, rfl⟩ := AddSubgroup.mem_sup.mp hz
  rw [map_add, add_sub_add_comm]
  refine AddSubgroup.add_mem _ (rel_FL V π n k' (AddSubgroup.sub_mem _ hr
    (Pj_rel V π (inv_R π R) hr))) ?_
  exact SpE_FL V π (fun x hx => ⟨hx.1.1, h x hx.1.1 hx.1.2 hx.2⟩) (Pj_sub V ht)

theorem col_front (x : Word A B) : col (front x) = col x := by
  induction x <;> simp_all [col, front]

theorem Dh_SpE {d k : ℕ} {z : Raw Q V} (hz : z ∈ SpE V (fun x => degree x = d ∧ col x = k)) :
    Dh V z ∈ SpE V (fun x => degree x + 1 = d ∧ col x + 1 = k) := by
  refine SpE_ind V (p := fun z => Dh V z ∈ SpE V (fun x => degree x + 1 = d ∧ col x + 1 = k))
    (by simp) ?_ ?_ ?_ hz
  · intro a b ha hb; rw [map_add]; exact AddSubgroup.add_mem _ ha hb
  · intro a ha; rw [map_neg]; exact AddSubgroup.neg_mem _ ha
  · rintro x m ⟨hd, hc⟩
    simp only [Dh, tensor_eval, dh, eval_gen]
    let t := ((TensorProduct.mk ℤ (Chains (Basis Q G)) V.M).flip m).toAddMonoidHom
    apply move (t.comp (send (pairWord (lastB x)))) _ (gradedBar (front x))
    intro y hy
    simp only [AddMonoidHom.comp_apply, send_gen, t, LinearMap.toAddMonoidHom_coe,
      LinearMap.flip_apply, TensorProduct.mk_apply]
    apply SpE_gen
    rw [degree_pairWord, col_pairWord]
    rw [col_front] at hy
    simp only [degree] at hd
    omega

theorem Dv_SpE {d k : ℕ} {z : Raw Q V} (hz : z ∈ SpE V (fun x => degree x = d ∧ col x = k)) :
    Dv V z ∈ SpE V (fun x => degree x + 1 = d ∧ col x = k) := by
  refine SpE_ind V (p := fun z => Dv V z ∈ SpE V (fun x => degree x + 1 = d ∧ col x = k))
    (by simp) ?_ ?_ ?_ hz
  · intro a b ha hb; rw [map_add]; exact AddSubgroup.add_mem _ ha hb
  · intro a ha; rw [map_neg]; exact AddSubgroup.neg_mem _ ha
  · rintro x m ⟨hd, hc⟩
    simp only [Dv, tensor_eval, dv, eval_gen, ← TensorProduct.smul_tmul']
    apply AddSubgroup.zsmul_mem
    let t := ((TensorProduct.mk ℤ (Chains (Basis Q G)) V.M).flip m).toAddMonoidHom
    apply move (t.comp (send (fun b => pairWord b (front x)))) _ (gradedBar (lastB x))
    intro y hy
    simp only [AddMonoidHom.comp_apply, send_gen, t, LinearMap.toAddMonoidHom_coe,
      LinearMap.flip_apply, TensorProduct.mk_apply]
    apply SpE_gen
    rw [degree_pairWord, col_pairWord, col_front]
    simp only [degree] at hd
    omega

theorem DD_h {d k : ℕ} {z : Raw Q V}
    (hz : z ∈ SpE V (fun x => degree x = d + 1 ∧ col x = k + 1)) :
    Pj V (fun x => degree x = d ∧ col x = k) (extendT V (doubleD Q G) z) = Dh V z := by
  rw [DD_split, map_add, Pj_fix V (SpE_mono V (fun x h => ⟨by omega, by omega⟩) (Dh_SpE V hz)),
    Pj_kill V (fun x h h' => by omega) (Dv_SpE V hz), add_zero]

theorem DD_v {d k : ℕ} {z : Raw Q V}
    (hz : z ∈ SpE V (fun x => degree x = d + 1 ∧ col x = k)) :
    Pj V (fun x => degree x = d ∧ col x = k) (extendT V (doubleD Q G) z) = Dv V z := by
  rw [DD_split, map_add, Pj_kill V (fun x h h' => by omega) (Dh_SpE V hz),
    Pj_fix V (SpE_mono V (fun x h => ⟨by omega, by omega⟩) (Dv_SpE V hz)), zero_add]

theorem Θ_SpE (ι : K →* G) {q : ℕ} (o : Word Q Unit) {y : Jc V} (hy : y ∈ degJ V ι q) :
    Θ V o y ∈ SpE V (fun x => degree x = col o + q ∧ col x = col o) := by
  refine AddSubgroup.closure_induction
    (p := fun y _ => Θ V o y ∈ SpE V (fun x => degree x = col o + q ∧ col x = col o))
    ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨b, m, hb, rfl⟩
    rw [Θ_gen]
    apply SpE_gen
    rw [degree_pairWord, col_pairWord, hb]; exact ⟨rfl, rfl⟩
  · simp
  · intro a b _ _ ha hb; rw [map_add]; exact AddSubgroup.add_mem _ ha hb
  · intro a _ ha; rw [map_neg]; exact AddSubgroup.neg_mem _ ha

theorem Θ_relK (ι : K →* G) (π : G →* Q) (hk : ∀ g, π g = 1 ↔ ∃ k, ι k = g)
    (o : Word Q Unit) {y : Jc V} (hy : y ∈ relK V ι) : Θ V o y ∈ relations V (act π) := by
  refine AddSubgroup.closure_induction (p := fun y _ => Θ V o y ∈ relations V (act π))
    ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨k, x, m, rfl⟩
    have e : send (relabel (ι k * ·) id) x ⊗ₜ[ℤ] V.rho (ι k) m - x ⊗ₜ[ℤ] m =
        innerAct V (ι k) (x ⊗ₜ[ℤ] m) - x ⊗ₜ[ℤ] m := by rw [innerAct_tmul]
    have h1 : π (ι k) = 1 := (hk (ι k)).mpr ⟨k, rfl⟩
    have h2 : relabel (π (ι k) * ·) id o = o := relabel_triv _ (fun x => by simp [h1]) o
    have := balΘ V π (ι k) o (x ⊗ₜ[ℤ] m)
    rw [h2] at this
    rw [e, map_sub]; exact this
  · simp
  · intro a b _ _ ha hb; rw [map_add]; exact AddSubgroup.add_mem _ ha hb
  · intro a _ ha; rw [map_neg]; exact AddSubgroup.neg_mem _ ha

theorem sgn_sq {M : Type} [AddCommGroup M] (n : ℕ) (t : M) :
    ((-1 : ℤ) ^ n) • ((-1 : ℤ) ^ n • t) = t := by
  rw [smul_smul, ← mul_pow]; simp

end Proj

/-! ### Lifts: outer chains with cycle coefficients -/

theorem zs_apply {M N : Type} [AddCommGroup M] [AddCommGroup N] (k : ℤ) (f : M →+ N) (x : M) :
    (k • f) x = k • f x := rfl

section Lifts
variable (ι : K →* G) (π : G →* Q) (hk : ∀ g, π g = 1 ↔ ∃ k, ι k = g) (s : Q → G)
  (hs : ∀ a, π (s a) = a) (q : ℕ)

abbrev FZ := Word Q Unit →₀ Zc V ι q

def emb : FZ (Q := Q) V ι q →+ (Word Q Unit →₀ Jc V) :=
  Finsupp.mapRange.addMonoidHom (Zc V ι q).subtype

def ΘZ : FZ (Q := Q) V ι q →+ Raw Q V := (ΘJ V).comp (emb V ι q)

@[simp] theorem emb_apply (f : FZ (Q := Q) V ι q) (o : Word Q Unit) :
    emb V ι q f o = (f o).val := by simp [emb]

@[simp] theorem ΘZ_single (o : Word Q Unit) (z : Zc V ι q) :
    ΘZ V ι q (Finsupp.single o z) = Θ V o z.val := by
  simp [ΘZ, emb]

abbrev Wc := innerCoeff V ι π hk s hs q
abbrev Lc := Chains (Word Q Unit) ⊗[ℤ] (Wc V ι π hk s hs q).M

def hq : Zc V ι q →+ (Wc V ι π hk s hs q).M := QuotientAddGroup.mk' _

def κ : FZ (Q := Q) V ι q →+ Lc V ι π hk s hs q :=
  Finsupp.liftAddHom (fun o => ((TensorProduct.mk ℤ (Chains (Word Q Unit))
    (Wc V ι π hk s hs q).M (gen o)).toAddMonoidHom).comp (hq V ι π hk s hs q))

@[simp] theorem κ_single (o : Word Q Unit) (z : Zc V ι q) :
    κ V ι π hk s hs q (Finsupp.single o z) = gen o ⊗ₜ[ℤ] hq V ι π hk s hs q z := by
  simp [κ]

def τ : Chains (Word Q Unit) →+ (Zc V ι q →+ FZ (Q := Q) V ι q) :=
  lin (fun o => Finsupp.singleAddHom o)

def dZ : FZ (Q := Q) V ι q →+ FZ (Q := Q) V ι q :=
  Finsupp.liftAddHom (fun o => τ V ι q (barD Q (gen o)))

@[simp] theorem dZ_single (o : Word Q Unit) (z : Zc V ι q) :
    dZ V ι q (Finsupp.single o z) = τ V ι q (barD Q (gen o)) z := by
  simp [dZ]

theorem κ_τ (e : Chains (Word Q Unit)) (z : Zc V ι q) :
    κ V ι π hk s hs q (τ V ι q e z) = e ⊗ₜ[ℤ] hq V ι π hk s hs q z := by
  refine byGen (P := fun e => κ V ι π hk s hs q (τ V ι q e z) = e ⊗ₜ[ℤ] hq V ι π hk s hs q z) e
    (by simp) ?_ ?_ ?_
  · intro a b ha hb
    rw [map_add, AddMonoidHom.add_apply, map_add, ha, hb, TensorProduct.add_tmul]
  · intro k a ha
    rw [map_zsmul, zs_apply, map_zsmul, ha, TensorProduct.smul_tmul']
  · intro o; simp [τ]

theorem ΘZ_τ (e : Chains (Word Q Unit)) (z : Zc V ι q) :
    ΘZ V ι q (τ V ι q e z) = ΘL V e z.val := by
  refine byGen (P := fun e => ΘZ V ι q (τ V ι q e z) = ΘL V e z.val) e (by simp) ?_ ?_ ?_
  · intro a b ha hb
    rw [map_add, AddMonoidHom.add_apply, map_add, ha, hb, map_add, AddMonoidHom.add_apply]
  · intro k a ha
    rw [map_zsmul, zs_apply, map_zsmul, ha, map_zsmul, zs_apply]
  · intro o; simp [τ, ΘL_gen']

theorem κ_dZ (f : FZ (Q := Q) V ι q) :
    κ V ι π hk s hs q (dZ V ι q f) = (outerPres (Wc V ι π hk s hs q)).d (κ V ι π hk s hs q f) := by
  have e : (κ V ι π hk s hs q).comp (dZ V ι q) =
      ((outerPres (Wc V ι π hk s hs q)).d).comp (κ V ι π hk s hs q) := by
    apply Finsupp.addHom_ext
    intro o z
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, dZ_single, κ_τ, κ_single]
    show _ = extendT (Wc V ι π hk s hs q) (barD Q) (gen o ⊗ₜ[ℤ] _)
    rw [tensor_eval]
  exact DFunLike.congr_fun e f

theorem ΘZ_dZ (f : FZ (Q := Q) V ι q) : ΘZ V ι q (dZ V ι q f) = Dh V (ΘZ V ι q f) := by
  have e : (ΘZ (Q := Q) V ι q).comp (dZ V ι q) = (Dh V).comp (ΘZ V ι q) := by
    apply Finsupp.addHom_ext
    intro o z
    simp only [AddMonoidHom.comp_apply, dZ_single, ΘZ_τ, ΘZ_single, Dh_Θ]
  exact DFunLike.congr_fun e f

include hk in
theorem Dv_ΘZ (f : FZ (Q := Q) V ι q) : Dv V (ΘZ V ι q f) ∈ relations V (act π) := by
  have : f ∈ (relations V (act π)).comap ((Dv V).comp (ΘZ V ι q)) := by
    apply finsupp_mem
    intro o z
    show Dv V (ΘZ V ι q (Finsupp.single o z)) ∈ relations V (act π)
    rw [ΘZ_single, Dv_Θ]
    exact AddSubgroup.zsmul_mem _ (Θ_relK V ι π hk o z.property.2) _
  exact this

/-- Finitely supported lifts supported on outer simplices satisfying R. -/
def supp (R : Word Q Unit → Prop) : AddSubgroup (FZ (Q := Q) V ι q) where
  carrier := {f | ∀ o, ¬ R o → f o = 0}
  zero_mem' := by intro o _; rfl
  add_mem' := by
    intro a b ha hb o h
    simp [ha o h, hb o h]
  neg_mem' := by
    intro a ha o h
    simp [ha o h]

theorem single_supp {R : Word Q Unit → Prop} {o : Word Q Unit} (h : R o) (z : Zc V ι q) :
    Finsupp.single o z ∈ supp V ι q R := by
  classical
  intro o' h'
  have : o ≠ o' := fun e => h' (e ▸ h)
  simp [Finsupp.single_apply, this]

theorem τ_supp {R : Word Q Unit → Prop} {e : Chains (Word Q Unit)} (he : e ∈ spanZ R)
    (z : Zc V ι q) : τ V ι q e z ∈ supp V ι q R :=
  move ((AddMonoidHom.eval z).comp (τ V ι q)) (fun o ho => by
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.eval_apply_apply, τ, eval_gen,
      Finsupp.singleAddHom_apply]
    exact single_supp V ι q ho z) he

theorem dZ_supp {k : ℕ} {f : FZ (Q := Q) V ι q} (hf : f ∈ supp V ι q (fun o => col o = k)) :
    dZ V ι q f ∈ supp V ι q (fun o => col o + 1 = k) := by
  rw [dZ, Finsupp.liftAddHom_apply]
  apply sum_mem
  intro o ho
  have hc : col o = k := by
    by_contra h
    exact (Finsupp.mem_support_iff.mp ho) (hf o h)
  exact τ_supp V ι q (move (AddMonoidHom.id _) (fun y hy => basic y (show col y + 1 = k by omega))
    (gradedBar o)) _

theorem ΘZ_SpE {p : ℕ} {f : FZ (Q := Q) V ι q} (hf : f ∈ supp V ι q (fun o => col o = p)) :
    ΘZ V ι q f ∈ SpE V (fun x => degree x = p + q ∧ col x = p) := by
  rw [ΘZ, AddMonoidHom.comp_apply, ΘJ, Finsupp.liftAddHom_apply]
  apply sum_mem
  intro o ho
  have hc : col o = p := by
    by_contra h
    apply Finsupp.mem_support_iff.mp ho
    simp [hf o h]
  have := Θ_SpE V ι o (emb_apply V ι q f o ▸ (f o).property.1)
  rw [hc] at this
  exact this

theorem κ_zero {f : FZ (Q := Q) V ι q} (h : ∀ o, (f o).val ∈ Bc V ι q) :
    κ V ι π hk s hs q f = 0 := by
  rw [κ, Finsupp.liftAddHom_apply]
  apply Finset.sum_eq_zero
  intro o _
  have : hq V ι π hk s hs q (f o) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr (h o)
  simp [this]

def evO (o : Word Q Unit) : Lc V ι π hk s hs q →+ (Wc V ι π hk s hs q).M := by
  haveI := Classical.decEq (Word Q Unit)
  exact TensorProduct.liftAddHom (R := ℤ)
    (lin (fun u => if u = o then AddMonoidHom.id _ else 0))
    (by intro r u h; simp only [map_zsmul]; rfl)

theorem evO_κ (o : Word Q Unit) (f : FZ (Q := Q) V ι q) :
    evO V ι π hk s hs q o (κ V ι π hk s hs q f) = hq V ι π hk s hs q (f o) := by
  classical
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, Finsupp.add_apply, map_add]
  | single a z =>
    rw [κ_single]
    simp only [evO, TensorProduct.liftAddHom_tmul, eval_gen]
    by_cases h : a = o
    · subst h; simp
    · simp [h, Finsupp.single_apply]

theorem κ_comp {f : FZ (Q := Q) V ι q} (h : κ V ι π hk s hs q f = 0) (o : Word Q Unit) :
    (f o).val ∈ Bc V ι q := by
  have := evO_κ V ι π hk s hs q o f
  rw [h, map_zero] at this
  exact (QuotientAddGroup.eq_zero_iff (N := (Bc V ι q).comap (Zc V ι q).subtype) (f o)).mp this.symm

theorem κ_lift_deg {p : ℕ} {w : Lc V ι π hk s hs q}
    (hw : w ∈ (outerPres (Wc V ι π hk s hs q)).deg p) :
    ∃ f ∈ supp V ι q (fun o => col o = p), κ V ι π hk s hs q f = w := by
  refine AddSubgroup.closure_induction (p := fun w _ =>
    ∃ f ∈ supp V ι q (fun o => col o = p), κ V ι π hk s hs q f = w) ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨u, h, hu, rfl⟩
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective h
    exact ⟨Finsupp.single u z, single_supp V ι q hu z, by rw [κ_single]; rfl⟩
  · exact ⟨0, AddSubgroup.zero_mem _, map_zero _⟩
  · rintro a b _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, AddSubgroup.add_mem _ hf hg, map_add _ _ _⟩
  · rintro a _ ⟨f, hf, rfl⟩
    exact ⟨-f, AddSubgroup.neg_mem _ hf, map_neg _ _⟩

theorem κ_lift_rel {w : Lc V ι π hk s hs q} (hw : w ∈ (outerPres (Wc V ι π hk s hs q)).rel) :
    ∃ r : FZ (Q := Q) V ι q, ΘZ V ι q r ∈ relations V (act π) ∧ κ V ι π hk s hs q r = w := by
  refine AddSubgroup.closure_induction (p := fun w _ =>
    ∃ r : FZ (Q := Q) V ι q, ΘZ V ι q r ∈ relations V (act π) ∧ κ V ι π hk s hs q r = w)
    ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨a, u, h, rfl⟩
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective h
    refine ⟨τ V ι q (send (relabel (a * ·) id) u) (actZ V ι π hk q (s a) z) - τ V ι q u z, ?_, ?_⟩
    · rw [map_sub, ΘZ_τ, ΘZ_τ, actZ_val]
      refine byGen (P := fun u => ΘL V (send (relabel (a * ·) id) u) (innerAct V (s a) z.val) -
        ΘL V u z.val ∈ relations V (act π)) u (by simp) ?_ ?_ ?_
      · intro x y hx hy
        simp only [map_add, AddMonoidHom.add_apply]
        rw [add_sub_add_comm]; exact AddSubgroup.add_mem _ hx hy
      · intro k x hx
        simp only [map_zsmul, AddMonoidHom.smul_apply, ← smul_sub]
        exact AddSubgroup.zsmul_mem _ hx _
      · intro o
        rw [send_gen, ΘL_gen', ΘL_gen']
        have := balΘ V π (s a) o z.val
        rwa [hs] at this
    · rw [map_sub, κ_τ, κ_τ]
      simp only [balance]
      rfl
  · exact ⟨0, by simp, map_zero _⟩
  · rintro a b _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, by rw [map_add]; exact AddSubgroup.add_mem _ hf hg, map_add _ _ _⟩
  · rintro a _ ⟨f, hf, rfl⟩
    exact ⟨-f, by rw [map_neg]; exact AddSubgroup.neg_mem _ hf, map_neg _ _⟩

end Lifts

/-! ### Comparing the filtered complex with the bar models -/

section Compare
variable (ι : K →* G) (π : G →* Q) (hk : ∀ g, π g = 1 ↔ ∃ k, ι k = g) (s : Q → G)
  (hs : ∀ a, π (s a) = a) (q : ℕ)

abbrev DD : Raw Q V →+ Raw Q V := extendT V (doubleD Q G)

theorem Pj_congr {P P' : Basis Q G → Prop} (h : ∀ x, P x ↔ P' x) : Pj V P = Pj V P' := by
  rw [show P = P' from funext fun x => propext (h x)]

theorem SpE_zero {P : Basis Q G → Prop} (h : ∀ x, ¬ P x) {z : Raw Q V} (hz : z ∈ SpE V P) :
    z = 0 := by
  rw [← Pj_fix V hz]; exact Pj_kill V (fun x hx _ => h x hx) hz

theorem Pj_D_h {d k : ℕ} {z : Raw Q V} (hz : z ∈ SpE V (fun x => degree x = d ∧ col x = k)) :
    Pj V (fun x => degree x + 1 = d ∧ col x + 1 = k) (DD V z) = Dh V z := by
  rw [DD_split, map_add, Pj_fix V (Dh_SpE V hz),
    Pj_kill V (fun x h h' => by omega) (Dv_SpE V hz), add_zero]

theorem Pj_D_v {d k : ℕ} {z : Raw Q V} (hz : z ∈ SpE V (fun x => degree x = d ∧ col x = k)) :
    Pj V (fun x => degree x + 1 = d ∧ col x = k) (DD V z) = Dv V z := by
  rw [DD_split, map_add, Pj_kill V (fun x h h' => by omega) (Dh_SpE V hz),
    Pj_fix V (Dv_SpE V hz), zero_add]

include hk in
theorem bdry {p' : ℕ} (o : Word Q Unit) (ho : col o = p') {z : Jc V} (hz : z ∈ Bc V ι q) :
    Θ V o z ∈ FL V π (p'+q) ((p' : ℤ) - 1) ⊔ (FL V π (p'+q+1) p').map (DD V) := by
  obtain ⟨_, hz2⟩ := hz
  obtain ⟨r, hr, w, hw, e⟩ := AddSubgroup.mem_sup.mp hz2
  obtain ⟨y, hy, rfl⟩ := hw
  rw [← e, map_add]
  refine AddSubgroup.add_mem _ (le_sup_left (a := FL V π (p'+q) ((p' : ℤ) - 1))
    (rel_FL V π _ _ (Θ_relK V ι π hk o hr))) ?_
  have hv := Dv_Θ V o y
  have e2 : Θ V o ((innerPres V ι).d y) = ((-1 : ℤ) ^ col o) • Dv V (Θ V o y) := by
    rw [hv, sgn_sq]; rfl
  rw [e2]
  apply AddSubgroup.zsmul_mem
  have hS := Θ_SpE V ι o hy
  have e3 : Dv V (Θ V o y) = DD V (Θ V o y) - Dh V (Θ V o y) := by
    rw [DD_split]; abel
  rw [e3]
  apply AddSubgroup.sub_mem
  · apply le_sup_right (a := FL V π (p'+q) ((p' : ℤ) - 1))
    refine ⟨Θ V o y, SpE_FL V π (fun x hx => ⟨by omega, by omega⟩) hS, rfl⟩
  · apply le_sup_left (a := FL V π (p'+q) ((p' : ℤ) - 1))
    exact SpE_FL V π (fun x hx => ⟨by omega, by omega⟩) (Dh_SpE V hS)

theorem liftRel {p' : ℕ} {f : FZ (Q := Q) V ι q} (hf : f ∈ supp V ι q (fun o => col o = p'))
    (hr : κ V ι π hk s hs q f ∈ (outerPres (Wc V ι π hk s hs q)).rel) :
    ΘZ V ι q f ∈ FL V π (p'+q) ((p' : ℤ) - 1) ⊔ (FL V π (p'+q+1) p').map (DD V) := by
  obtain ⟨r, hrr, hκ⟩ := κ_lift_rel V ι π hk s hs q hr
  have he : κ V ι π hk s hs q (f - r) = 0 := by rw [map_sub, hκ, sub_self]
  have hc := κ_comp V ι π hk s hs q he
  let R : ℕ → ℕ → Prop := fun d c => d = p' + q ∧ c = p'
  have h1 : ΘZ V ι q f = Pj V (fun x => R (degree x) (col x)) (ΘZ V ι q f) :=
    (Pj_fix V (ΘZ_SpE V ι q hf)).symm
  rw [h1, show f = r + (f - r) by abel, map_add, map_add]
  refine AddSubgroup.add_mem _ (le_sup_left (a := FL V π (p'+q) ((p' : ℤ) - 1))
    (rel_FL V π _ _ (Pj_rel V π (inv_R π R) hrr))) ?_
  rw [ΘZ, AddMonoidHom.comp_apply, ΘJ, Finsupp.liftAddHom_apply, map_finsuppSum]
  apply sum_mem
  intro o _
  beta_reduce
  have hb : (emb V ι q (f - r)) o ∈ Bc V ι q := by rw [emb_apply]; exact hc o
  have hS := Θ_SpE V ι o hb.1
  by_cases h : col o = p'
  · rw [Pj_fix V (SpE_mono V (fun x hx => ⟨by omega, by omega⟩) hS)]
    exact bdry V ι π hk q o h hb
  · rw [Pj_kill V (fun x hx hx' => h (by simp only [R] at hx; omega)) hS]
    exact AddSubgroup.zero_mem _

/-- Outer chains with inner coefficients in degree q', supported in column k. -/
def FS (k q' : ℕ) : AddSubgroup (Word Q Unit →₀ Jc V) where
  carrier := {f | ∀ o, (col o = k → f o ∈ degJ V ι q') ∧ (col o ≠ k → f o = 0)}
  zero_mem' := by intro o; simp [AddSubgroup.zero_mem]
  add_mem' := by
    intro a b ha hb o
    exact ⟨fun h => AddSubgroup.add_mem _ ((ha o).1 h) ((hb o).1 h),
      fun h => by simp [(ha o).2 h, (hb o).2 h]⟩
  neg_mem' := by
    intro a ha o
    exact ⟨fun h => AddSubgroup.neg_mem _ ((ha o).1 h), fun h => by simp [(ha o).2 h]⟩

theorem ΩJ_FS {k q' : ℕ} {c : Raw Q V}
    (hc : c ∈ SpE V (fun x => degree x = k + q' ∧ col x = k)) : ΩJ V c ∈ FS V ι k q' := by
  classical
  refine SpE_ind V (p := fun c => ΩJ V c ∈ FS V ι k q') (by simp [AddSubgroup.zero_mem]) ?_ ?_ ?_ hc
  · intro a b ha hb; rw [map_add]; exact AddSubgroup.add_mem _ ha hb
  · intro a ha; rw [map_neg]; exact AddSubgroup.neg_mem _ ha
  · rintro x m ⟨hd, hcx⟩ o
    rw [ΩJ_gen]
    by_cases h : front x = o
    · subst h
      refine ⟨fun _ => ?_, fun h' => (h' (by rw [col_front, hcx])).elim⟩
      rw [Finsupp.single_eq_same]
      exact AddSubgroup.subset_closure ⟨lastB x, m, by simp only [degree] at hd; omega, rfl⟩
    · constructor <;> intro _ <;> simp [Finsupp.single_apply, h]

theorem NJ_FS {k q' : ℕ} {f : Word Q Unit →₀ Jc V} (hf : f ∈ FS V ι k q') :
    NJ V s f ∈ FS V ι k q' := by
  classical
  rw [NJ, Finsupp.liftAddHom_apply]
  apply sum_mem
  intro o ho
  have hc : col o = k := by
    by_contra h
    exact (Finsupp.mem_support_iff.mp ho) ((hf o).2 h)
  intro o'
  simp only [AddMonoidHom.comp_apply, Finsupp.singleAddHom_apply]
  by_cases h : nrm o = o'
  · subst h
    rw [Finsupp.single_eq_same]
    exact ⟨fun _ => innerAct_deg V ι _ ((hf o).1 hc), fun h' => (h' (by rw [col_nrm, hc])).elim⟩
  · constructor <;> intro _ <;> simp [Finsupp.single_apply, h]

theorem resZ (g : Word Q Unit →₀ Jc V) (h : ∀ o, g o ∈ Zc V ι q) :
    ∃ f : FZ (Q := Q) V ι q, emb V ι q f = g := by
  classical
  refine ⟨Finsupp.mapRange (fun y => if hy : y ∈ Zc V ι q then (⟨y, hy⟩ : Zc V ι q) else 0)
    (by split <;> rfl) g, ?_⟩
  ext o
  simp [dif_pos (h o)]

include hk s hs in
theorem norm_lift {p : ℕ} {c : Raw Q V} (hc : c ∈ SpE V (fun x => degree x = p + q ∧ col x = p))
    (hv : Dv V c ∈ relations V (act π)) :
    ∃ f ∈ supp V ι q (fun o => col o = p), ΘZ V ι q f - c ∈ relations V (act π) := by
  let g := NJ V s (ΩJ V c)
  have hg : g ∈ FS V ι p q := NJ_FS V ι s (ΩJ_FS V ι hc)
  have hd : ∀ o, dJ V (g o) ∈ relK V ι := by
    intro o
    have h1 : ΘJ V (VJ V (ΩJ V c)) ∈ relations V (act π) := by
      rw [← Dv_ΘJ, ΘJ_ΩJ]; exact hv
    have h2 := ΛN V ι π hk s hs h1 o
    rw [ΩJ_ΘJ, VJ_NJ, VJ_apply] at h2
    rw [← sgn_sq (col o) (dJ V (g o))]
    exact AddSubgroup.zsmul_mem _ h2 _
  have hz : ∀ o, g o ∈ Zc V ι q := by
    intro o
    by_cases h : col o = p
    · exact ⟨(hg o).1 h, hd o⟩
    · rw [(hg o).2 h]; exact AddSubgroup.zero_mem _
  obtain ⟨f, hf⟩ := resZ V ι q g hz
  refine ⟨f, ?_, ?_⟩
  · intro o ho
    apply Subtype.ext
    have := congrArg (fun f => f o) hf
    simp only [emb_apply] at this
    rw [this, (hg o).2 ho]; rfl
  · rw [ΘZ, AddMonoidHom.comp_apply, hf]
    have := ΘJ_NJ V π s hs (ΩJ V c)
    rwa [ΘJ_ΩJ] at this

def NZ : FZ (Q := Q) V ι q →+ FZ (Q := Q) V ι q :=
  Finsupp.liftAddHom (fun o => (Finsupp.singleAddHom (nrm o)).comp (actZ V ι π hk q (gq s o)))

theorem emb_NZ (f : FZ (Q := Q) V ι q) :
    emb V ι q (NZ V ι π hk s q f) = NJ V s (emb V ι q f) := by
  have e : (emb V ι q).comp (NZ V ι π hk s q) = (NJ V s).comp (emb V ι q) := by
    apply Finsupp.addHom_ext
    intro o z
    simp [NZ, emb]
  exact DFunLike.congr_fun e f

theorem faith {f : FZ (Q := Q) V ι q} (hf : ΘZ V ι q f ∈ relations V (act π)) :
    κ V ι π hk s hs q f ∈ (outerPres (Wc V ι π hk s hs q)).rel := by
  have h1 : ∀ f, κ V ι π hk s hs q (NZ V ι π hk s q f) - κ V ι π hk s hs q f ∈
      (outerPres (Wc V ι π hk s hs q)).rel := by
    intro f
    have : f ∈ ((outerPres (Wc V ι π hk s hs q)).rel).comap
        ((κ V ι π hk s hs q).comp (NZ V ι π hk s q) - κ V ι π hk s hs q) := by
      apply finsupp_mem
      intro o z
      show κ V ι π hk s hs q (NZ V ι π hk s q (Finsupp.single o z)) -
        κ V ι π hk s hs q (Finsupp.single o z) ∈ (outerPres (Wc V ι π hk s hs q)).rel
      simp only [NZ, Finsupp.liftAddHom_apply_single, AddMonoidHom.comp_apply,
        Finsupp.singleAddHom_apply, κ_single]
      apply AddSubgroup.subset_closure
      refine ⟨(first o)⁻¹, gen o, hq V ι π hk s hs q z, ?_⟩
      simp only [balance, send_gen]
      rfl
    exact this
  have h2 : ΘZ V ι q (NZ V ι π hk s q f) ∈ relations V (act π) := by
    have := AddSubgroup.add_mem _ (ΘJ_NJ V π s hs (emb V ι q f)) hf
    rw [ΘZ, AddMonoidHom.comp_apply, emb_NZ]
    rwa [ΘZ, AddMonoidHom.comp_apply, sub_add_cancel] at this
  have h3 : ∀ o, ((NZ V ι π hk s q f) o).val ∈ relK V ι := by
    intro o
    rw [← emb_apply, emb_NZ]
    have h4 := ΛN V ι π hk s hs h2 o
    rw [ΘZ, AddMonoidHom.comp_apply, emb_NZ, ΩJ_ΘJ] at h4
    have h5 := ΛNN V ι π hk s hs (emb V ι q f) o
    have := AddSubgroup.sub_mem _ h4 h5
    rwa [sub_sub_cancel] at this
  have h4 : κ V ι π hk s hs q (NZ V ι π hk s q f) = 0 :=
    κ_zero V ι π hk s hs q (fun o => bd_of_rel V ι ((NZ V ι π hk s q f) o).property.1 (h3 o))
  have := AddSubgroup.neg_mem _ (h1 f)
  rwa [h4, zero_sub, neg_neg] at this

theorem vbl {k : ℕ} {b : Raw Q V} (hb : b ∈ SpE V (fun x => degree x = k + (q+1) ∧ col x = k)) :
    ∃ f : FZ (Q := Q) V ι q, ΘZ V ι q f = Dv V b ∧ κ V ι π hk s hs q f = 0 := by
  have hβ := ΩJ_FS V ι hb
  have hγ : ∀ o, VJ V (ΩJ V b) o ∈ Zc V ι q ∧ VJ V (ΩJ V b) o ∈ Bc V ι q := by
    intro o
    rw [VJ_apply]
    by_cases h : col o = k
    · exact ⟨AddSubgroup.zsmul_mem _ (cyc_of_d V ι ((hβ o).1 h)) _,
        AddSubgroup.zsmul_mem _ (bd_of_d V ι ((hβ o).1 h)) _⟩
    · rw [(hβ o).2 h, map_zero, smul_zero]
      exact ⟨AddSubgroup.zero_mem _, AddSubgroup.zero_mem _⟩
  obtain ⟨f, hf⟩ := resZ V ι q _ (fun o => (hγ o).1)
  refine ⟨f, ?_, ?_⟩
  · rw [ΘZ, AddMonoidHom.comp_apply, hf, ← Dv_ΘJ, ΘJ_ΩJ]
  · apply κ_zero
    intro o
    rw [← emb_apply, hf]
    exact (hγ o).2

end Compare

/-! ### The comparison map and the isomorphism -/

theorem sq_iso {A A' : Type} [AddCommGroup A] [AddCommGroup A']
    (Z B : AddSubgroup A) (Z' B' : AddSubgroup A') (Φ : A →+ A' ⧸ B')
    (h1 : ∀ w ∈ Z, ∃ x ∈ Z', Φ w = QuotientAddGroup.mk x)
    (h2 : ∀ w ∈ Z, w ∈ B → Φ w = 0)
    (h3 : ∀ x ∈ Z', ∃ w ∈ Z, Φ w = QuotientAddGroup.mk x)
    (h4 : ∀ w ∈ Z, Φ w = 0 → w ∈ B) :
    Nonempty (Z ⧸ B.comap Z.subtype ≃+ Z' ⧸ B'.comap Z'.subtype) := by
  let ψ := Φ.comp Z.subtype
  let μ := (QuotientAddGroup.mk' B').comp Z'.subtype
  have k1 : B.comap Z.subtype = ψ.ker := by
    ext w
    rw [AddMonoidHom.mem_ker]
    exact ⟨fun h => h2 w.val w.property h, fun h => h4 w.val w.property h⟩
  have k2 : B'.comap Z'.subtype = μ.ker := by
    ext x
    rw [AddSubgroup.mem_comap, AddMonoidHom.mem_ker]
    exact (QuotientAddGroup.eq_zero_iff _).symm
  have r : ψ.range = μ.range := by
    ext y
    constructor
    · rintro ⟨w, rfl⟩
      obtain ⟨x, hx, e⟩ := h1 w.val w.property
      exact ⟨⟨x, hx⟩, e.symm⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨w, hw, e⟩ := h3 x.val x.property
      exact ⟨⟨w, hw⟩, e⟩
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq k1).trans
    ((QuotientAddGroup.quotientKerEquivRange ψ).trans ((AddEquiv.addSubgroupCongr r).trans
      ((QuotientAddGroup.quotientKerEquivRange μ).symm.trans
        (QuotientAddGroup.quotientAddEquivOfEq k2).symm)))⟩

section Final
variable (ι : K →* G) (π : G →* Q) (hk : ∀ g, π g = 1 ↔ ∃ k, ι k = g) (s : Q → G)
  (hs : ∀ a, π (s a) = a) (q : ℕ)

abbrev TT : Model (Raw Q V) := induced V (doubleD Q G) (piece Q G) (relations V (act π))

theorem FL_congr {n n' : ℕ} {k k' : ℤ} (hn : n = n') (hk : k = k') : FL V π n k = FL V π n' k' := by
  subst hn hk; rfl

theorem FL_mono {n : ℕ} {k l : ℤ} (h : k ≤ l) : FL V π n k ≤ FL V π n l :=
  sup_le_sup_left (SpE_mono V (fun x hx => ⟨hx.1, hx.2.trans h⟩)) _

theorem FL_D' {n : ℕ} {k : ℤ} {z : Raw Q V} (hz : z ∈ FL V π n k) : DD V z ∈ FL V π (n-1) k := by
  have := (valid V π).2.2.2.2.1 n k z (by rw [filt_eq]; exact hz)
  rwa [filt_eq] at this

theorem FL_D {n : ℕ} {k : ℤ} {z : Raw Q V} (hz : z ∈ FL V π (n+1) k) : DD V z ∈ FL V π n k := by
  have := FL_D' V π hz
  rwa [Nat.add_sub_cancel] at this

theorem DD_rel {z : Raw Q V} (hz : z ∈ relations V (act π)) : DD V z ∈ relations V (act π) :=
  (valid V π).2.1 z hz

theorem FL_cy (p q : ℕ) : FL V π (p+q+1) p ≤ (TT V π).cy (p+q+1) ((p : ℤ)+1) 1 := by
  intro y hy
  refine ⟨?_, ?_⟩
  · rw [filt_eq]; exact FL_mono V π (by omega) hy
  · show DD V y ∈ (TT V π).filt (p+q+1-1) ((p : ℤ)+1-1)
    rw [filt_eq, Nat.add_sub_cancel, add_sub_cancel_right]
    exact FL_D V π hy

theorem FL_OB (p q : ℕ) : FL V π (p+q) ((p : ℤ) - 1) ≤ (TT V π).outerBoundaries (p+q) p := by
  rw [← filt_eq]; exact le_sup_left

theorem rel_OB (p q : ℕ) : relations V (act π) ≤ (TT V π).outerBoundaries (p+q) p :=
  le_trans (rel_FL V π _ _) (FL_OB V π p q)

theorem bdry_OB (p q : ℕ) :
    FL V π (p+q) ((p : ℤ) - 1) ⊔ (FL V π (p+q+1) p).map (DD V) ≤
      (TT V π).outerBoundaries (p+q) p :=
  sup_le_sup (by rw [filt_eq]) (AddSubgroup.map_mono (FL_cy V π p q))

def Φ (p : ℕ) : Lc V ι π hk s hs q →+ Raw Q V ⧸ (TT V π).outerBoundaries (p+q) p :=
  TensorProduct.liftAddHom (R := ℤ) (lin (fun o => if h : col o = p then
      QuotientAddGroup.lift _ ((QuotientAddGroup.mk' _).comp ((Θ V o).comp (Zc V ι q).subtype))
        (by
          intro z hz
          rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
            QuotientAddGroup.eq_zero_iff]
          exact bdry_OB V π p q (bdry V ι π hk q o h hz))
    else 0)) (by intro r u w; simp only [map_zsmul]; rfl)

theorem Φ_single (p : ℕ) (o : Word Q Unit) (z : Zc V ι q) :
    Φ V ι π hk s hs q p (κ V ι π hk s hs q (Finsupp.single o z)) =
      QuotientAddGroup.mk (Pj V (fun x => degree x = p + q ∧ col x = p) (Θ V o z.val)) := by
  rw [κ_single]
  have hS := Θ_SpE V ι o z.property.1
  simp only [Φ, TensorProduct.liftAddHom_tmul, eval_gen]
  by_cases h : col o = p
  · rw [dif_pos h, Pj_fix V (SpE_mono V (fun x hx => ⟨by omega, by omega⟩) hS)]
    rfl
  · rw [dif_neg h, Pj_kill V (fun x hx hx' => h (by omega)) hS]
    rfl

theorem Φ_κ (p : ℕ) (f : FZ (Q := Q) V ι q) :
    Φ V ι π hk s hs q p (κ V ι π hk s hs q f) =
      QuotientAddGroup.mk (Pj V (fun x => degree x = p + q ∧ col x = p) (ΘZ V ι q f)) := by
  have e : (Φ V ι π hk s hs q p).comp (κ V ι π hk s hs q) =
      (QuotientAddGroup.mk' _).comp ((Pj V (fun x => degree x = p + q ∧ col x = p)).comp
        (ΘZ V ι q)) := by
    apply Finsupp.addHom_ext
    intro o z
    simp only [AddMonoidHom.comp_apply, Φ_single, ΘZ_single]
    rfl
  exact DFunLike.congr_fun e f

theorem Φ_κ' (p : ℕ) {f : FZ (Q := Q) V ι q} (hf : f ∈ supp V ι q (fun o => col o = p)) :
    Φ V ι π hk s hs q p (κ V ι π hk s hs q f) = QuotientAddGroup.mk (ΘZ V ι q f) := by
  rw [Φ_κ, Pj_fix V (ΘZ_SpE V ι q hf)]

theorem Φ_rel (p : ℕ) {w : Lc V ι π hk s hs q} (hw : w ∈ (outerPres (Wc V ι π hk s hs q)).rel) :
    Φ V ι π hk s hs q p w = 0 := by
  obtain ⟨r, hr, rfl⟩ := κ_lift_rel V ι π hk s hs q hw
  rw [Φ_κ]
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  exact rel_OB V π p q (Pj_rel V π (inv_R π (fun d c => d = p + q ∧ c = p)) hr)

theorem κ_deg {p : ℕ} {f : FZ (Q := Q) V ι q} (hf : f ∈ supp V ι q (fun o => col o = p)) :
    κ V ι π hk s hs q f ∈ (outerPres (Wc V ι π hk s hs q)).deg p := by
  rw [κ, Finsupp.liftAddHom_apply]
  apply sum_mem
  intro o ho
  have hc : col o = p := by
    by_contra h
    exact (Finsupp.mem_support_iff.mp ho) (hf o h)
  exact AddSubgroup.subset_closure ⟨o, _, hc, rfl⟩

theorem dZ_zero {f : FZ (Q := Q) V ι q} (hf : f ∈ supp V ι q (fun o => col o = 0)) :
    dZ V ι q f = 0 := by
  have h := dZ_supp V ι q hf
  ext o
  exact congrArg Subtype.val (h o (by omega))

theorem dZ_supp' {p : ℕ} {f : FZ (Q := Q) V ι q} (hf : f ∈ supp V ι q (fun o => col o = p + 1)) :
    dZ V ι q f ∈ supp V ι q (fun o => col o = p) := by
  have h := dZ_supp V ι q hf
  intro o ho
  exact h o (by omega)

theorem c1 (p : ℕ) : ∀ w ∈ (outerPres (Wc V ι π hk s hs q)).cycles p,
    ∃ x ∈ (TT V π).outerCycles (p+q) p, Φ V ι π hk s hs q p w = QuotientAddGroup.mk x := by
  intro w hw
  obtain ⟨f, hf, rfl⟩ := κ_lift_deg V ι π hk s hs q hw.1
  have hS := ΘZ_SpE V ι q hf
  refine ⟨ΘZ V ι q f, ⟨⟨?_, ?_⟩, ?_⟩, Φ_κ' V ι π hk s hs q p hf⟩
  · rw [filt_eq]; exact SpE_FL V π (fun x hx => ⟨hx.1, by omega⟩) hS
  · show DD V (ΘZ V ι q f) ∈ (TT V π).filt (p+q-1) ((p : ℤ) - 1)
    rw [filt_eq, DD_split]
    exact AddSubgroup.add_mem _ (SpE_FL V π (fun x hx => ⟨by omega, by omega⟩) (Dh_SpE V hS))
      (rel_FL V π _ _ (Dv_ΘZ V ι π hk q f))
  · show DD V (ΘZ V ι q f) ∈ (TT V π).filt (p+q-1) ((p : ℤ) - 2) ⊔
      ((TT V π).filt (p+q) ((p : ℤ) - 1)).map (DD V)
    rw [filt_eq, filt_eq, DD_split]
    refine AddSubgroup.add_mem _ ?_ (le_sup_left (a := FL V π (p+q-1) ((p : ℤ) - 2))
      (rel_FL V π _ _ (Dv_ΘZ V ι π hk q f)))
    rw [← ΘZ_dZ]
    cases p with
    | zero => rw [dZ_zero V ι q hf, map_zero]; exact AddSubgroup.zero_mem _
    | succ p' =>
      have hd := dZ_supp' V ι q hf
      have hr : κ V ι π hk s hs q (dZ V ι q f) ∈ (outerPres (Wc V ι π hk s hs q)).rel := by
        rw [κ_dZ]; exact hw.2
      have := liftRel V ι π hk s hs q hd hr
      have e1 : FL V π (p'+q) ((p' : ℤ) - 1) = FL V π (p'+1+q-1) (((p'+1 : ℕ) : ℤ) - 2) :=
        FL_congr V π (by omega) (by push_cast; omega)
      have e2 : FL V π (p'+q+1) (p' : ℤ) = FL V π (p'+1+q) (((p'+1 : ℕ) : ℤ) - 1) :=
        FL_congr V π (by omega) (by push_cast; omega)
      rw [e1, e2] at this
      exact this

theorem c2 (p : ℕ) : ∀ w ∈ (outerPres (Wc V ι π hk s hs q)).bounds p,
    Φ V ι π hk s hs q p w = 0 := by
  intro w hw
  obtain ⟨r, hr, u, hu, e⟩ := AddSubgroup.mem_sup.mp hw.2
  obtain ⟨v, hv, rfl⟩ := hu
  rw [← e, map_add, Φ_rel V ι π hk s hs q p hr, zero_add]
  obtain ⟨g, hg, rfl⟩ := κ_lift_deg V ι π hk s hs q hv
  show Φ V ι π hk s hs q p ((outerPres (Wc V ι π hk s hs q)).d (κ V ι π hk s hs q g)) = 0
  rw [← κ_dZ, Φ_κ' V ι π hk s hs q p (dZ_supp' V ι q hg), ΘZ_dZ]
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  have hS := ΘZ_SpE V ι q hg
  have e2 : Dh V (ΘZ V ι q g) = DD V (ΘZ V ι q g) - Dv V (ΘZ V ι q g) := by rw [DD_split]; abel
  rw [e2]
  refine AddSubgroup.sub_mem _ ?_ (rel_OB V π p q (Dv_ΘZ V ι π hk q g))
  apply le_sup_right (a := (TT V π).filt (p+q) ((p : ℤ) - 1))
  refine ⟨ΘZ V ι q g, ⟨?_, ?_⟩, rfl⟩
  · rw [filt_eq]; exact SpE_FL V π (fun x hx => ⟨by omega, by omega⟩) hS
  · show DD V (ΘZ V ι q g) ∈ (TT V π).filt (p+q+1-1) ((p : ℤ)+1-1)
    rw [filt_eq, Nat.add_sub_cancel, add_sub_cancel_right, DD_split]
    exact AddSubgroup.add_mem _ (SpE_FL V π (fun x hx => ⟨by omega, by omega⟩) (Dh_SpE V hS))
      (rel_FL V π _ _ (Dv_ΘZ V ι π hk q g))

theorem c3 (p : ℕ) : ∀ x ∈ (TT V π).outerCycles (p+q) p,
    ∃ w ∈ (outerPres (Wc V ι π hk s hs q)).cycles p,
      Φ V ι π hk s hs q p w = QuotientAddGroup.mk x := by
  intro x hx
  let R : ℕ → ℕ → Prop := fun d c => d = p + q ∧ c = p
  let c := Pj V (fun x => R (degree x) (col x)) x
  have hx1 : x ∈ FL V π (p+q) p := by rw [← filt_eq]; exact hx.1.1
  have hxc : x - c ∈ FL V π (p+q) ((p : ℤ) - 1) :=
    split_FL V π R (fun x' hd hc hn => by simp only [R] at hn; omega) hx1
  have hcS : c ∈ SpE V (fun x => degree x = p + q ∧ col x = p) := Pj_mem V _ x
  have hDx : DD V x ∈ FL V π (p+q-1) ((p : ℤ) - 1) := by
    have := hx.1.2; rwa [filt_eq] at this
  have hDc : DD V c ∈ FL V π (p+q-1) ((p : ℤ) - 1) := by
    have := AddSubgroup.sub_mem _ hDx (FL_D' V π hxc)
    rwa [← map_sub, sub_sub_cancel] at this
  have hvc : Dv V c ∈ relations V (act π) := by
    rw [← Pj_D_v V hcS]
    exact proj_FL V π (fun d c => d + 1 = p + q ∧ c = p) (fun x h h1 h2 => by omega) hDc
  obtain ⟨f, hf, hfc⟩ := norm_lift V ι π hk s hs q hcS hvc
  refine ⟨κ V ι π hk s hs q f, ⟨κ_deg V ι π hk s hs q hf, ?_⟩, ?_⟩
  · show (outerPres (Wc V ι π hk s hs q)).d (κ V ι π hk s hs q f) ∈
      (outerPres (Wc V ι π hk s hs q)).rel
    rw [← κ_dZ]
    cases p with
    | zero => rw [dZ_zero V ι q hf, map_zero]; exact AddSubgroup.zero_mem _
    | succ p' =>
      have hS := ΘZ_SpE V ι q hf
      have hyx : ΘZ V ι q f - x ∈ FL V π (p'+1+q) (((p'+1 : ℕ) : ℤ) - 1) := by
        have := AddSubgroup.sub_mem _ (rel_FL V π (p'+1+q) (((p'+1 : ℕ) : ℤ) - 1) hfc) hxc
        rwa [sub_sub_sub_cancel_right] at this
      let S := FL V π (p'+1+q-1) (((p'+1 : ℕ) : ℤ) - 2) ⊔
        (FL V π (p'+1+q) (((p'+1 : ℕ) : ℤ) - 1)).map (DD V)
      have hDx2 : DD V x ∈ S := by
        have := hx.2; rwa [filt_eq, filt_eq] at this
      have hDy : DD V (ΘZ V ι q f) ∈ S := by
        have e : DD V (ΘZ V ι q f) = DD V x + DD V (ΘZ V ι q f - x) := by
          rw [← map_add, add_sub_cancel]
        rw [e]
        exact AddSubgroup.add_mem _ hDx2 (le_sup_right (a := FL V π (p'+1+q-1)
          (((p'+1 : ℕ) : ℤ) - 2)) ⟨_, hyx, rfl⟩)
      have hDh : Dh V (ΘZ V ι q f) ∈ S := by
        have e : Dh V (ΘZ V ι q f) = DD V (ΘZ V ι q f) - Dv V (ΘZ V ι q f) := by
          rw [DD_split]; abel
        rw [e]
        exact AddSubgroup.sub_mem _ hDy (le_sup_left (a := FL V π (p'+1+q-1)
          (((p'+1 : ℕ) : ℤ) - 2)) (rel_FL V π _ _ (Dv_ΘZ V ι π hk q f)))
      obtain ⟨a, ha, u, hu, eab⟩ := AddSubgroup.mem_sup.mp hDh
      obtain ⟨b, hb, rfl⟩ := hu
      let R0 : ℕ → ℕ → Prop := fun d c => d = p' + 1 + q ∧ c = p'
      let b0 := Pj V (fun x => R0 (degree x) (col x)) b
      have hbb : b - b0 ∈ FL V π (p'+1+q) ((p' : ℤ) - 1) :=
        split_FL V π R0 (fun x' hd hc hn => by simp only [R0] at hn; push_cast at hc; omega) hb
      have hb0 : b0 ∈ SpE V (fun x => degree x = p' + (q+1) ∧ col x = p') :=
        SpE_mono V (fun x h => ⟨by simp only [R0] at h; omega, h.2⟩) (Pj_mem V _ b)
      obtain ⟨f'', hf1, hf2⟩ := vbl V ι π hk s hs q hb0
      let PE : ℕ → ℕ → Prop := fun d c => d + 1 = p' + 1 + q ∧ c = p'
      have hE : ΘZ V ι q (dZ V ι q f - f'') ∈ relations V (act π) := by
        rw [map_sub, ΘZ_dZ, hf1]
        have hDhS : Dh V (ΘZ V ι q f) ∈ SpE V (fun x => PE (degree x) (col x)) :=
          SpE_mono V (fun x h => ⟨by omega, by omega⟩) (Dh_SpE V hS)
        have hv0 : Pj V (fun x => PE (degree x) (col x)) (DD V b0) = Dv V b0 := by
          rw [Pj_congr V (P' := fun x => degree x + 1 = p' + (q+1) ∧ col x = p')
            (fun x => by simp only [PE]; omega)]
          exact Pj_D_v V hb0
        have h_a : Pj V (fun x => PE (degree x) (col x)) a ∈ relations V (act π) :=
          proj_FL V π PE (fun x h h1 h2 => by simp only [PE] at h; push_cast at h2; omega) ha
        have h_r : Pj V (fun x => PE (degree x) (col x)) (DD V (b - b0)) ∈ relations V (act π) :=
          proj_FL V π PE (fun x h h1 h2 => by simp only [PE] at h; omega) (FL_D' V π hbb)
        have key : Dh V (ΘZ V ι q f) - Dv V b0 =
            Pj V (fun x => PE (degree x) (col x)) a +
              Pj V (fun x => PE (degree x) (col x)) (DD V (b - b0)) := by
          have e1 : DD V b = DD V b0 + DD V (b - b0) := by rw [← map_add, add_sub_cancel]
          rw [← Pj_fix V hDhS, ← eab, map_add, e1, map_add, hv0]
          abel
        rw [key]
        exact AddSubgroup.add_mem _ h_a h_r
      have := faith V ι π hk s hs q hE
      rwa [map_sub, hf2, sub_zero] at this
  · rw [Φ_κ' V ι π hk s hs q p hf]
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    apply FL_OB V π p q
    have := AddSubgroup.sub_mem _ (rel_FL V π (p+q) ((p : ℤ) - 1) hfc) hxc
    rwa [sub_sub_sub_cancel_right] at this

theorem c4 (p : ℕ) : ∀ w ∈ (outerPres (Wc V ι π hk s hs q)).cycles p,
    Φ V ι π hk s hs q p w = 0 → w ∈ (outerPres (Wc V ι π hk s hs q)).bounds p := by
  intro w hw h0
  obtain ⟨f, hf, rfl⟩ := κ_lift_deg V ι π hk s hs q hw.1
  rw [Φ_κ' V ι π hk s hs q p hf] at h0
  have hOB := (QuotientAddGroup.eq_zero_iff _).mp h0
  obtain ⟨a, ha, u, hu, eay⟩ := AddSubgroup.mem_sup.mp hOB
  obtain ⟨y, hy, rfl⟩ := hu
  have eay' : a + DD V y = ΘZ V ι q f := eay
  have ha' : a ∈ FL V π (p+q) ((p : ℤ) - 1) := by rwa [filt_eq] at ha
  have hy1 : y ∈ FL V π (p+q+1) ((p : ℤ) + 1) := by have := hy.1; rwa [filt_eq] at this
  have hy2 : DD V y ∈ FL V π (p+q) p := by
    have := hy.2
    rwa [filt_eq, Nat.add_sub_cancel, add_sub_cancel_right] at this
  let R1 : ℕ → ℕ → Prop := fun d c => d = p + q + 1 ∧ c = p + 1
  let y1 := Pj V (fun x => R1 (degree x) (col x)) y
  have hyy1 : y - y1 ∈ FL V π (p+q+1) p :=
    split_FL V π R1 (fun x' hd hc hn => by simp only [R1] at hn; omega) hy1
  have hy1S : y1 ∈ SpE V (fun x => degree x = (p+1) + q ∧ col x = p+1) :=
    SpE_mono V (fun x h => ⟨by simp only [R1] at h; omega, h.2⟩) (Pj_mem V _ y)
  have hDy1 : DD V y1 ∈ FL V π (p+q) p := by
    have := AddSubgroup.sub_mem _ hy2 (FL_D V π hyy1)
    rwa [← map_sub, sub_sub_cancel] at this
  have hvy1 : Dv V y1 ∈ relations V (act π) := by
    rw [← Pj_D_v V hy1S]
    exact proj_FL V π (fun d c => d + 1 = (p+1) + q ∧ c = p+1) (fun x h h1 h2 => by omega) hDy1
  obtain ⟨g, hg, hgy⟩ := norm_lift V ι π hk s hs q hy1S hvy1
  let R0 : ℕ → ℕ → Prop := fun d c => d = p + q + 1 ∧ c = p
  let y0 := Pj V (fun x => R0 (degree x) (col x)) (y - y1)
  have hrest : (y - y1) - y0 ∈ FL V π (p+q+1) ((p : ℤ) - 1) :=
    split_FL V π R0 (fun x' hd hc hn => by simp only [R0] at hn; omega) hyy1
  have hy0S : y0 ∈ SpE V (fun x => degree x = p + (q+1) ∧ col x = p) :=
    SpE_mono V (fun x h => ⟨by simp only [R0] at h; omega, h.2⟩) (Pj_mem V _ _)
  obtain ⟨f'', hf1, hf2⟩ := vbl V ι π hk s hs q hy0S
  let PE : ℕ → ℕ → Prop := fun d c => d = p + q ∧ c = p
  have hE : ΘZ V ι q (f - dZ V ι q g - f'') ∈ relations V (act π) := by
    rw [map_sub, map_sub, ΘZ_dZ, hf1]
    have hS := ΘZ_SpE V ι q hf
    have hgS := ΘZ_SpE V ι q hg
    have h_a : Pj V (fun x => PE (degree x) (col x)) a ∈ relations V (act π) :=
      proj_FL V π PE (fun x h h1 h2 => by simp only [PE] at h; omega) ha'
    have h_r : Pj V (fun x => PE (degree x) (col x)) (DD V ((y - y1) - y0)) ∈
        relations V (act π) :=
      proj_FL V π PE (fun x h h1 h2 => by simp only [PE] at h; omega) (FL_D V π hrest)
    have h_y1 : Pj V (fun x => PE (degree x) (col x)) (DD V y1) = Dh V y1 := by
      rw [Pj_congr V (P' := fun x => degree x + 1 = (p+1) + q ∧ col x + 1 = p+1)
        (fun x => by simp only [PE]; omega)]
      exact Pj_D_h V hy1S
    have h_y0 : Pj V (fun x => PE (degree x) (col x)) (DD V y0) = Dv V y0 := by
      rw [Pj_congr V (P' := fun x => degree x + 1 = p + (q+1) ∧ col x = p)
        (fun x => by simp only [PE]; omega)]
      exact Pj_D_v V hy0S
    have h_ν : Dh V (y1 - ΘZ V ι q g) ∈ relations V (act π) := by
      have hνS : y1 - ΘZ V ι q g ∈ SpE V (fun x => degree x = (p+1) + q ∧ col x = p+1) :=
        AddSubgroup.sub_mem _ hy1S hgS
      have hν : y1 - ΘZ V ι q g ∈ relations V (act π) := by
        have := AddSubgroup.neg_mem _ hgy; rwa [neg_sub] at this
      rw [← Pj_D_h V hνS]
      exact Pj_rel V π (inv_R π (fun d c => d + 1 = (p+1) + q ∧ c + 1 = p+1)) (DD_rel V π hν)
    have h_dec : DD V y = DD V y1 + DD V y0 + DD V ((y - y1) - y0) := by
      rw [← map_add, ← map_add]; congr 1; abel
    have key : ΘZ V ι q f - Dh V (ΘZ V ι q g) - Dv V y0 =
        Pj V (fun x => PE (degree x) (col x)) a +
          Pj V (fun x => PE (degree x) (col x)) (DD V ((y - y1) - y0)) +
          Dh V (y1 - ΘZ V ι q g) := by
      rw [← Pj_fix V (show ΘZ V ι q f ∈ SpE V (fun x => PE (degree x) (col x)) from hS),
        ← eay', map_add, h_dec, map_add, map_add, h_y1, h_y0, map_sub (Dh V)]
      abel
    rw [key]
    exact AddSubgroup.add_mem _ (AddSubgroup.add_mem _ h_a h_r) h_ν
  have hrel := faith V ι π hk s hs q hE
  rw [map_sub, map_sub, hf2, sub_zero, κ_dZ] at hrel
  refine ⟨hw.1, AddSubgroup.mem_sup.mpr ⟨_, hrel, _, ⟨κ V ι π hk s hs q g,
    κ_deg V ι π hk s hs q hg, rfl⟩, sub_add_cancel _ _⟩⟩

theorem e2_iso (p : ℕ) :
    Nonempty ((TT V π).iterated (p+q) p ≃+ (outerPres (Wc V ι π hk s hs q)).H p) := by
  obtain ⟨e⟩ := sq_iso _ _ _ _ (Φ V ι π hk s hs q p) (c1 V ι π hk s hs q p)
    (fun w _ hb => c2 V ι π hk s hs q p w hb) (c3 V ι π hk s hs q p) (c4 V ι π hk s hs q p)
  exact ⟨e.symm⟩

end Final

theorem OMA.solution : type_of% @OMA.S_mo_315406.main := by
  intro K G Q _ _ _ ι π hi hp hk
  have res := freeResolution π
  refine ⟨restrictedOk ι hi, doubleD Q G, aug Q G, piece Q G, res, ?_⟩
  obtain ⟨_,hm,_,_,_,_,stable,split,_⟩ := res
  refine ⟨stable, ?_⟩
  intro V
  have validT := valid V π
  refine ⟨?_,validT,Classical.axiomOfChoice hp,?_,fun n k r => outside V n k r _,fun n k r => stabilize V n k r _⟩
  · intro n k
    obtain ⟨P,a,b,c⟩ := split n k
    exact faithful V π _ _ P a b c
  · intro s hs
    have eq : induced V (doubleD Q G) (piece Q G) (relations V (act π)) = lhsModel V ι π s := by
      rw [stages V ι π s hs hk hm]
      have h := funext (fun n => funext (fun k => columns V n k (twoStage V ι π s)))
      unfold lhsModel
      rw [← formula]
      exact congrArg (Model.mk (twoStage V ι π s) (extendT V (doubleD Q G))) h
    refine ⟨eq, fun p q => ?_, fun q => ?_⟩
    · rw [← eq]
      exact eTwo _ validT _ _
    · refine ⟨Wc V ι π hk s hs q, AddEquiv.refl _, ?_, fun p => ?_⟩
      · intro a z
        exact ⟨actZ V ι π hk q (s a) z, actZ_val V ι π hk q (s a) z, rfl⟩
      · obtain ⟨e1⟩ := eTwo _ validT (p+q) p
        obtain ⟨e2⟩ := e2_iso V ι π hk s hs q p
        exact ⟨e1.trans e2⟩
end
