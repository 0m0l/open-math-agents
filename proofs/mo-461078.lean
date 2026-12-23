import OMAStatements.S_mo_461078
import Mathlib

-- Problem: mo-461078
-- Upstream: https://mathoverflow.net/questions/461078
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_461078
open OMA.S_mo_461078

inductive T where
  | z
  | o
  | node (l : List T) (t : T)

abbrev A := T → Prop
def Holds (l : List T) (x : A) := ∀ t ∈ l, x t
def C (p : A → Prop) := ∀ x, p x → ∃ l, Holds l x ∧ ∀ y, Holds l y → p y
def D (f : A → A) := ∀ t, C fun x => f x t

lemma fixed (p : Prop) : C (fun _ => p) :=
  fun _ h => ⟨[], by simp [Holds], fun _ _ => h⟩

lemma ident : D (fun x => x) :=
  fun t _ h => ⟨[t], by simpa [Holds], fun _ hy => hy t (by simp)⟩

lemma both {p q} (hp : C p) (hq : C q) : C (fun x => p x ∧ q x) := by
  intro x h
  obtain ⟨l,a,b⟩ := hp x h.1
  obtain ⟨m,c,d⟩ := hq x h.2
  exact ⟨l ++ m, fun t ht => (List.mem_append.mp ht).elim (a t) (c t),
    fun y hy => ⟨b y fun t ht => hy t (List.mem_append_left _ ht),
      d y fun t ht => hy t (List.mem_append_right _ ht)⟩⟩

lemma someC {ι : Type} {p : A → ι → Prop} (h : ∀ i, C fun x => p x i) :
    C (fun x => ∃ i, p x i) := by
  rintro x ⟨i,hi⟩
  obtain ⟨l,a,b⟩ := h i x hi
  exact ⟨l,a,fun y hy => ⟨i,b y hy⟩⟩

lemma eitherC {p q} (hp : C p) (hq : C q) : C (fun x => p x ∨ q x) := by
  rintro x (h|h)
  · obtain ⟨l,a,b⟩ := hp x h
    exact ⟨l,a,fun y hy => Or.inl (b y hy)⟩
  · obtain ⟨l,a,b⟩ := hq x h
    exact ⟨l,a,fun y hy => Or.inr (b y hy)⟩

def ap (f x : A) : A := fun t => ∃ l, f (.node l t) ∧ Holds l x
def lam (f : A → A) : A
  | .node l t => f (fun u => u ∈ l) t
  | _ => False

lemma beta {f} (h : D f) (x : A) : ap (lam f) x = f x := by
  funext t
  apply propext
  constructor
  · rintro ⟨l,hl,hx⟩
    obtain ⟨m,a,b⟩ := h t (fun u => u ∈ l) hl
    exact b x fun u hu => hx u (a u hu)
  · intro ht
    obtain ⟨l,a,b⟩ := h t x ht
    exact ⟨l,b _ (fun _ hu => hu),a⟩

lemma appC {f g} (hf : D f) (hg : D g) : D (fun x => ap (f x) (g x)) := by
  intro t
  unfold ap
  apply someC
  intro l
  apply both (hf _)
  induction l with
  | nil => simp only [Holds, List.not_mem_nil, false_implies, implies_true]; exact fixed _
  | cons u l ih =>
    simp only [Holds, List.mem_cons, forall_eq_or_imp] at *
    exact both (hg u) ih

lemma lamC {f : A → A → A} (h : ∀ y, D fun x => f x y) :
    D (fun x => lam (f x)) := by
  rintro (_|_|⟨l,t⟩)
  · exact fixed _
  · exact fixed _
  · exact h _ t

def pair (x y : A) : A
  | .node [] t => x t
  | .node [_] t => y t
  | _ => False

def fst (x : A) : A := fun t => x (.node [] t)
def snd (x : A) : A := fun t => x (.node [.z] t)
def branch (f g x : A) : A := fun t =>
  (fst x .z ∧ ap f (snd x) t) ∨ (fst x .o ∧ ap g (snd x) t)

lemma pairC {f g} (hf : D f) (hg : D g) : D (fun x => pair (f x) (g x)) := by
  intro t
  cases t with
  | node l t =>
    match l with
    | [] => exact hf t
    | [_] => exact hg t
    | _::_::_ => exact fixed _
  | _ => exact fixed _

lemma branchC {f g a} (hf : D f) (hg : D g) (ha : D a) :
    D (fun x => branch (f x) (g x) (a x)) := by
  intro t
  have hs : D (fun x => snd (a x)) := fun u => ha (.node [.z] u)
  exact eitherC (both (ha _) (appC hf hs t)) (both (ha _) (appC hg hs t))

lemma constD (a : A) : D (fun _ => a) := fun _ => fixed _

def zero : A := fun t => t = .z
def one : A := fun t => t = .o

def algebra : PCA where
  A := A
  App f x y := ap f x = y
  app_func h k := h.symm.trans k
  k := lam fun a => lam fun _ => a
  k_spec a := ⟨_, beta (lamC fun _ => ident) a, beta (constD a)⟩
  s := lam fun a => lam fun b => lam fun c => ap (ap a c) (ap b c)
  s_spec a b := by
    refine ⟨_,beta ?_ a,_,beta ?_ b,?_⟩
    · exact lamC fun _ => lamC fun _ => appC (appC ident (constD _)) (constD _)
    · exact lamC fun _ => appC (constD _) (appC ident (constD _))
    · rintro c _ _ _ rfl rfl rfl
      exact beta (appC (appC (constD a) ident) (appC (constD b) ident)) c
  pair := pair
  fst := fst
  snd := snd
  fst_pair _ _ := rfl
  snd_pair _ _ := rfl
  tag0 := zero
  tag1 := one
  tag_ne h := by have a : zero .z := rfl; rw [h] at a; cases a
  pPair := lam fun a => lam (pair a)
  pPair_spec a := ⟨_, beta (lamC fun _ => pairC ident (constD _)) a,
    beta (pairC (constD a) ident)⟩
  pFst := lam fst
  pFst_spec := beta (f := fst) (fun t => ident (.node [] t))
  pSnd := lam snd
  pSnd_spec := beta (f := snd) (fun t => ident (.node [.z] t))
  pInl := lam (pair zero)
  pInl_spec := beta (pairC (constD zero) ident)
  pInr := lam (pair one)
  pInr_spec := beta (pairC (constD one) ident)
  pCase := lam fun f => lam fun g => lam (branch f g)
  pCase_spec f g := by
    refine ⟨_,beta ?_ f,_,beta ?_ g,?_,?_⟩
    · exact lamC fun _ => lamC fun _ => branchC ident (constD _) (constD _)
    · exact lamC fun _ => branchC (constD _) ident (constD _)
    all_goals
      rintro x _ h rfl
      rw [beta (branchC (constD f) (constD g) ident)]
      funext t
      simp [branch,h,zero,one]

variable {P : PCA} (M : RealizModel P) {n m : Nat}

lemma projCons (a : M.Vtr) (ρ : Fin n → M.Vtr) :
    (fun i => M.proj (envCons a ρ i)) = envCons (M.proj a) (fun i => M.proj (ρ i)) := by
  funext i
  rcases i with ⟨_|i,h⟩ <;> rfl

lemma projNil : (fun i => M.proj (envNil i)) = envNil := by
  funext i
  exact Fin.elim0 i


lemma renevalTrue (φ : Formula n) {m : Nat} (σ : Fin n → Fin m)
    (ρ : Fin m → M.V) (τ : Fin n → M.V) (h : ∀ i, ρ (σ i) = τ i)  :
    evalTrue M  ρ (φ.ren σ) ↔ evalTrue M  τ φ := by
  induction φ generalizing m  with
  | atom => simp only [Formula.ren, evalTrue, h]
  | bot => simp only [Formula.ren, evalTrue]
  | and a b ia ib | or a b ia ib | imp a b ia ib =>
    simp only [Formula.ren, evalTrue, ia σ ρ τ h, ib σ ρ τ h]
  | all a ih | ex a ih =>
    simp only [Formula.ren, evalTrue]
    all_goals
      first | apply forall_congr' | apply exists_congr
      intro v
      apply ih
      rintro ⟨_|i,hk⟩
      · rfl
      · exact h ⟨i,Nat.lt_of_succ_lt_succ hk⟩

lemma subevalTrue (φ : Formula (n+1)) (t : Fin n) (ρ : Fin n → M.V)  :
    evalTrue M  ρ (φ.subst0 t) ↔ evalTrue M  (envCons (ρ t) ρ) φ := by
  apply renevalTrue
  rintro ⟨_|i,hk⟩ <;> rfl

lemma wkevalTrue (φ : Formula n) (ρ : Fin n → M.V) (a : M.V)  :
    evalTrue M  (envCons a ρ) φ.weaken ↔ evalTrue M  ρ φ :=
  renevalTrue M φ _ _ _ (fun _ => rfl)


lemma renRealizes (φ : Formula n) {m : Nat} (σ : Fin n → Fin m)
    (ρ : Fin m → M.Vtr) (τ : Fin n → M.Vtr) (h : ∀ i, ρ (σ i) = τ i) (e : P.A) :
    Realizes M e ρ (φ.ren σ) ↔ Realizes M e τ φ := by
  induction φ generalizing m e with
  | atom => simp only [Formula.ren, Realizes, h]
  | bot => simp only [Formula.ren, Realizes]
  | and a b ia ib | or a b ia ib | imp a b ia ib =>
    simp only [Formula.ren, Realizes, ia σ ρ τ h, ib σ ρ τ h]
  | all a ih | ex a ih =>
    simp only [Formula.ren, Realizes]
    all_goals
      first | apply forall_congr' | apply exists_congr
      intro v
      apply ih
      rintro ⟨_|i,hk⟩
      · rfl
      · exact h ⟨i,Nat.lt_of_succ_lt_succ hk⟩

lemma subRealizes (φ : Formula (n+1)) (t : Fin n) (ρ : Fin n → M.Vtr) (e : P.A) :
    Realizes M e ρ (φ.subst0 t) ↔ Realizes M e (envCons (ρ t) ρ) φ := by
  apply renRealizes
  rintro ⟨_|i,hk⟩ <;> rfl

lemma wkRealizes (φ : Formula n) (ρ : Fin n → M.Vtr) (a : M.Vtr) (e : P.A) :
    Realizes M e (envCons a ρ) φ.weaken ↔ Realizes M e ρ φ :=
  renRealizes M φ _ _ _ (fun _ => rfl) e


lemma renRealizesRT (φ : Formula n) {m : Nat} (σ : Fin n → Fin m)
    (ρ : Fin m → M.Vtr) (τ : Fin n → M.Vtr) (h : ∀ i, ρ (σ i) = τ i) (e : P.A) :
    RealizesRT M e ρ (φ.ren σ) ↔ RealizesRT M e τ φ := by
  induction φ generalizing m e with
  | atom => simp only [Formula.ren, RealizesRT, h]
  | bot => simp only [Formula.ren, RealizesRT]
  | and a b ia ib | or a b ia ib | imp a b ia ib =>
    simp only [Formula.ren, RealizesRT, ia σ ρ τ h, ib σ ρ τ h, renevalTrue M a σ (fun i => M.proj (ρ i)) (fun i => M.proj (τ i)) (fun i => congrArg M.proj (h i)), renevalTrue M b σ (fun i => M.proj (ρ i)) (fun i => M.proj (τ i)) (fun i => congrArg M.proj (h i))]
  | all a ih | ex a ih =>
    simp only [Formula.ren, RealizesRT]
    all_goals
      first
      | apply and_congr
        · apply forall_congr'
          intro v
          apply renevalTrue
          rintro ⟨_|i,hk⟩
          · rfl
          · exact congrArg M.proj (h ⟨i,Nat.lt_of_succ_lt_succ hk⟩)
      | skip
      first | apply forall_congr' | apply exists_congr
      intro v
      apply ih
      rintro ⟨_|i,hk⟩
      · rfl
      · exact h ⟨i,Nat.lt_of_succ_lt_succ hk⟩

lemma subRealizesRT (φ : Formula (n+1)) (t : Fin n) (ρ : Fin n → M.Vtr) (e : P.A) :
    RealizesRT M e ρ (φ.subst0 t) ↔ RealizesRT M e (envCons (ρ t) ρ) φ := by
  apply renRealizesRT
  rintro ⟨_|i,hk⟩ <;> rfl

lemma wkRealizesRT (φ : Formula n) (ρ : Fin n → M.Vtr) (a : M.Vtr) (e : P.A) :
    RealizesRT M e (envCons a ρ) φ.weaken ↔ RealizesRT M e ρ φ :=
  renRealizesRT M φ _ _ _ (fun _ => rfl) e


lemma extract (e : P.A) (ρ : Fin n → M.Vtr) (φ : Formula n) :
    RealizesRT M e ρ φ → evalTrue M (fun i => M.proj (ρ i)) φ := by
  induction φ generalizing e with
  | atom => exact M.atomRealRT_sound _ _ _
  | bot => exact id
  | and a b ia ib =>
    simp only [RealizesRT, evalTrue]
    exact fun h => ⟨ia _ _ h.1,ib _ _ h.2⟩
  | or a b ia ib =>
    simp only [RealizesRT, evalTrue]
    exact fun h => h.elim (fun l => Or.inl (ia _ _ l.2)) (fun r => Or.inr (ib _ _ r.2))
  | imp | all => simp only [RealizesRT, evalTrue]; exact And.left
  | ex a ih =>
    simp only [RealizesRT, evalTrue]
    rintro ⟨v,h⟩
    exact ⟨M.proj v, projCons M v ρ ▸ ih e _ h⟩

lemma identity (P : PCA) : ∃ i : P.A, ∀ x, P.App i x x := by
  obtain ⟨_,_,i,_,hi⟩ := P.s_spec P.k P.k
  refine ⟨i,fun x => ?_⟩
  obtain ⟨k,h,g⟩ := P.k_spec x
  exact hi x k k x h h (g k)


lemma valid {φ : Formula n} (h : IQCProof φ) (ρ : Fin n → M.V) : evalTrue M ρ φ := by
  induction h with
  | mp _ _ i j => exact i ρ (j ρ)
  | allI _ i =>
    simp only [evalTrue]
    exact fun h v => i (envCons v ρ) ((wkevalTrue M _ _ _).mpr h)
  | exE _ i =>
    simp only [evalTrue]
    rintro ⟨v,h⟩
    exact (wkevalTrue M _ _ v).mp (i (envCons v ρ) h)
  | axAllE a t =>
    simp only [evalTrue, subevalTrue]
    exact fun h => h _
  | axExI a t =>
    simp only [evalTrue, subevalTrue]
    exact fun h => ⟨_,h⟩
  | _ => simp only [evalTrue]; grind


lemma soundRealizes {φ : Formula n} (h : IQCProof φ) :
    ∃ e, ∀ ρ, Realizes M e ρ φ := by
  induction h with
  | axK a b =>
    refine ⟨P.k,fun ρ => ?_⟩
    simp only [Realizes]

    intro x hx
    obtain ⟨k,hk,h⟩ := P.k_spec x
    exact ⟨k,hk, fun y _ => ⟨x,h y,hx⟩⟩
  | axS a b c =>
    refine ⟨P.s,fun ρ => ?_⟩
    simp only [Realizes]

    intro f hf
    obtain ⟨u,hu,_⟩ := P.s_spec f P.k
    refine ⟨u,hu, ?_⟩
    intro g hg
    obtain ⟨v,hv,w,hw,hs⟩ := P.s_spec f g
    obtain rfl := P.app_func hu hv
    refine ⟨w,hw, ?_⟩
    intro x hx
    obtain ⟨y,hy,fy⟩ := hf x hx
    obtain ⟨z,hz,gz⟩ := hg x hx
    obtain ⟨r,hr,q⟩ := fy z gz
    exact ⟨r,hs x y z r hy hz hr,q⟩
  | axAndI a b =>
    refine ⟨P.pPair,fun ρ => ?_⟩
    simp only [Realizes]

    intro x hx
    obtain ⟨u,h,k⟩ := P.pPair_spec x
    refine ⟨u,h, fun y hy => ⟨_,k y,?_⟩⟩
    rw [P.fst_pair,P.snd_pair]
    exact ⟨hx,hy⟩
  | axAndEL a b =>
    refine ⟨P.pFst,fun ρ => ?_⟩
    simp only [Realizes]
    exact fun x h => ⟨_,P.pFst_spec x,h.1⟩
  | axOrIL a b =>
    refine ⟨P.pInl,fun ρ => ?_⟩
    simp only [Realizes]
    refine fun x h => ⟨_,P.pInl_spec x,Or.inl ?_⟩
    rw [P.fst_pair,P.snd_pair]
    exact ⟨rfl,h⟩
  | axAndER a b =>
    refine ⟨P.pSnd,fun ρ => ?_⟩
    simp only [Realizes]
    exact fun x h => ⟨_,P.pSnd_spec x,h.2⟩
  | axOrIR a b =>
    refine ⟨P.pInr,fun ρ => ?_⟩
    simp only [Realizes]
    refine fun x h => ⟨_,P.pInr_spec x,Or.inr ?_⟩
    rw [P.fst_pair,P.snd_pair]
    exact ⟨rfl,h⟩
  | axOrE a b c =>
    refine ⟨P.pCase,fun ρ => ?_⟩
    simp only [Realizes]

    intro f hf
    obtain ⟨u,hu,_⟩ := P.pCase_spec f P.k
    refine ⟨u,hu, ?_⟩
    intro g hg
    obtain ⟨v,hv,w,hw,hl,hr⟩ := P.pCase_spec f g
    obtain rfl := P.app_func hu hv
    refine ⟨w,hw, ?_⟩
    rintro x (h|h)
    · obtain ⟨r,p,q⟩ := hf _ h.2
      exact ⟨r,hl x r h.1 p,q⟩
    · obtain ⟨r,p,q⟩ := hg _ h.2
      exact ⟨r,hr x r h.1 p,q⟩
  | axBotE a =>
    refine ⟨P.k,fun ρ => ?_⟩
    simp only [Realizes]
    exact fun _ h => h.elim
  | axAllE a t =>
    obtain ⟨i,hi⟩ := identity P
    refine ⟨i,fun ρ => ?_⟩
    simp only [Realizes, subRealizes]
    exact fun x h => ⟨x,hi x,h _⟩
  | axExI a t =>
    obtain ⟨i,hi⟩ := identity P
    refine ⟨i,fun ρ => ?_⟩
    simp only [Realizes, subRealizes]
    exact fun x h => ⟨x,hi x,_,h⟩
  | mp _ _ i j =>
    obtain ⟨f,hf⟩ := i
    obtain ⟨x,hx⟩ := j
    simp only [Realizes] at hf
    obtain ⟨y,hy,_⟩ := (hf fun _ => M.inhab) x (hx _)
    refine ⟨y,fun ρ => ?_⟩
    obtain ⟨z,hz,q⟩ := (hf ρ) x (hx ρ)
    exact P.app_func hz hy ▸ q
  | @allI n a b h i =>
    obtain ⟨f,hf⟩ := i
    refine ⟨f,fun ρ => ?_⟩
    simp only [Realizes]

    intro x hx
    simp only [Realizes] at hf
    have step := fun v => (hf (envCons v ρ)) x ((wkRealizes M a ρ v x).mpr hx)
    obtain ⟨y,hy,_⟩ := step M.inhab
    refine ⟨y,hy, ?_⟩
    intro v
    obtain ⟨z,hz,q⟩ := step v
    exact P.app_func hz hy ▸ q
  | @exE n a b h i =>
    obtain ⟨f,hf⟩ := i
    refine ⟨f,fun ρ => ?_⟩
    simp only [Realizes]

    rintro x ⟨v,hx⟩
    simp only [Realizes] at hf
    obtain ⟨y,hy,q⟩ := (hf (envCons v ρ)) x hx
    exact ⟨y,hy,(wkRealizes M b ρ v y).mp q⟩

lemma soundRealizesRT {φ : Formula n} (h : IQCProof φ) :
    ∃ e, ∀ ρ, RealizesRT M e ρ φ := by
  induction h with
  | axK a b =>
    refine ⟨P.k,fun ρ => ?_⟩
    simp only [RealizesRT, evalTrue]
    refine ⟨fun x _ => x, ?_⟩
    intro x hx
    obtain ⟨k,hk,h⟩ := P.k_spec x
    exact ⟨k,hk,fun _ => extract M _ _ a hx, fun y _ => ⟨x,h y,hx⟩⟩
  | axS a b c =>
    refine ⟨P.s,fun ρ => ?_⟩
    simp only [RealizesRT, evalTrue]
    refine ⟨fun f g x => f x (g x), ?_⟩
    intro f hf
    obtain ⟨u,hu,_⟩ := P.s_spec f P.k
    refine ⟨u,hu,fun g x => hf.1 x (g x), ?_⟩
    intro g hg
    obtain ⟨v,hv,w,hw,hs⟩ := P.s_spec f g
    obtain rfl := P.app_func hu hv
    refine ⟨w,hw,fun x => hf.1 x (hg.1 x), ?_⟩
    intro x hx
    obtain ⟨y,hy,fy⟩ := hf.2 x hx
    obtain ⟨z,hz,gz⟩ := hg.2 x hx
    obtain ⟨r,hr,q⟩ := fy.2 z gz
    exact ⟨r,hs x y z r hy hz hr,q⟩
  | axAndI a b =>
    refine ⟨P.pPair,fun ρ => ?_⟩
    simp only [RealizesRT, evalTrue]
    refine ⟨fun x y => ⟨x,y⟩, ?_⟩
    intro x hx
    obtain ⟨u,h,k⟩ := P.pPair_spec x
    refine ⟨u,h,fun y => ⟨extract M _ _ a hx,y⟩, fun y hy => ⟨_,k y,?_⟩⟩
    rw [P.fst_pair,P.snd_pair]
    exact ⟨hx,hy⟩
  | axAndEL a b =>
    refine ⟨P.pFst,fun ρ => ?_⟩
    simp only [RealizesRT, evalTrue]
    exact ⟨And.left, fun x h => ⟨_,P.pFst_spec x,h.1⟩⟩
  | axOrIL a b =>
    refine ⟨P.pInl,fun ρ => ?_⟩
    simp only [RealizesRT, evalTrue]
    refine ⟨Or.inl, fun x h => ⟨_,P.pInl_spec x,Or.inl ?_⟩⟩
    rw [P.fst_pair,P.snd_pair]
    exact ⟨rfl,h⟩
  | axAndER a b =>
    refine ⟨P.pSnd,fun ρ => ?_⟩
    simp only [RealizesRT, evalTrue]
    exact ⟨And.right, fun x h => ⟨_,P.pSnd_spec x,h.2⟩⟩
  | axOrIR a b =>
    refine ⟨P.pInr,fun ρ => ?_⟩
    simp only [RealizesRT, evalTrue]
    refine ⟨Or.inr, fun x h => ⟨_,P.pInr_spec x,Or.inr ?_⟩⟩
    rw [P.fst_pair,P.snd_pair]
    exact ⟨rfl,h⟩
  | axOrE a b c =>
    refine ⟨P.pCase,fun ρ => ?_⟩
    simp only [RealizesRT, evalTrue]
    refine ⟨fun f g h => h.elim f g, ?_⟩
    intro f hf
    obtain ⟨u,hu,_⟩ := P.pCase_spec f P.k
    refine ⟨u,hu,fun g h => h.elim hf.1 g, ?_⟩
    intro g hg
    obtain ⟨v,hv,w,hw,hl,hr⟩ := P.pCase_spec f g
    obtain rfl := P.app_func hu hv
    refine ⟨w,hw,fun h => h.elim hf.1 hg.1, ?_⟩
    rintro x (h|h)
    · obtain ⟨r,p,q⟩ := hf.2 _ h.2
      exact ⟨r,hl x r h.1 p,q⟩
    · obtain ⟨r,p,q⟩ := hg.2 _ h.2
      exact ⟨r,hr x r h.1 p,q⟩
  | axBotE a =>
    refine ⟨P.k,fun ρ => ?_⟩
    simp only [RealizesRT, evalTrue]
    exact ⟨False.elim, fun _ h => h.elim⟩
  | axAllE a t =>
    obtain ⟨i,hi⟩ := identity P
    refine ⟨i,fun ρ => ?_⟩
    simp only [RealizesRT, subRealizesRT, evalTrue, subevalTrue]
    exact ⟨fun h => h _, fun x h => ⟨x,hi x,h.2 _⟩⟩
  | axExI a t =>
    obtain ⟨i,hi⟩ := identity P
    refine ⟨i,fun ρ => ?_⟩
    simp only [RealizesRT, subRealizesRT, evalTrue, subevalTrue]
    exact ⟨fun h => ⟨_,h⟩, fun x h => ⟨x,hi x,_,h⟩⟩
  | mp _ _ i j =>
    obtain ⟨f,hf⟩ := i
    obtain ⟨x,hx⟩ := j
    simp only [RealizesRT] at hf
    obtain ⟨y,hy,_⟩ := (hf fun _ => M.inhab).2 x (hx _)
    refine ⟨y,fun ρ => ?_⟩
    obtain ⟨z,hz,q⟩ := (hf ρ).2 x (hx ρ)
    exact P.app_func hz hy ▸ q
  | @allI n a b h i =>
    obtain ⟨f,hf⟩ := i
    refine ⟨f,fun ρ => ?_⟩
    simp only [RealizesRT, evalTrue]
    refine ⟨valid M (.allI h) _, ?_⟩
    intro x hx
    simp only [RealizesRT] at hf
    have step := fun v => (hf (envCons v ρ)).2 x ((wkRealizesRT M a ρ v x).mpr hx)
    obtain ⟨y,hy,_⟩ := step M.inhab
    refine ⟨y,hy,valid M (.allI h) _ (extract M x ρ a hx), ?_⟩
    intro v
    obtain ⟨z,hz,q⟩ := step v
    exact P.app_func hz hy ▸ q
  | @exE n a b h i =>
    obtain ⟨f,hf⟩ := i
    refine ⟨f,fun ρ => ?_⟩
    simp only [RealizesRT, evalTrue]
    refine ⟨valid M (.exE h) _, ?_⟩
    rintro x ⟨v,hx⟩
    simp only [RealizesRT] at hf
    obtain ⟨y,hy,q⟩ := (hf (envCons v ρ)).2 x hx
    exact ⟨y,hy,(wkRealizesRT M b ρ v y).mp q⟩

lemma truth (a : Formula 0) : InTheoryRT M a → evalTrue M envNil a := by
  rintro ⟨e,h⟩
  simpa only [projNil] using extract M e envNil a h

lemma negR (a : Formula 0) : InTheoryR M a.neg ↔ ¬ InTheoryR M a := by
  simp only [InTheoryR, Formula.neg, Realizes]
  constructor
  · rintro ⟨e,h⟩ ⟨x,hx⟩
    obtain ⟨_,_,q⟩ := h x hx
    exact q
  · exact fun h => ⟨P.k,fun x hx => (h ⟨x,hx⟩).elim⟩

lemma negRT (a : Formula 0) : InTheoryRT M a.neg ↔ ¬ evalTrue M envNil a := by
  simp only [InTheoryRT, Formula.neg, RealizesRT, evalTrue, projNil]
  constructor
  · exact fun ⟨_,h,_⟩ => h
  · exact fun h => ⟨P.k,h,fun x hx => (h (truth M a ⟨x,hx⟩)).elim⟩

lemma dp (a b : Formula 0) :
    (InTheoryR M (.or a b) → InTheoryR M a ∨ InTheoryR M b) ∧
    (InTheoryRT M (.or a b) → InTheoryRT M a ∨ InTheoryRT M b) := by
  simp only [InTheoryR, InTheoryRT, Realizes, RealizesRT]
  constructor <;> rintro ⟨x,h⟩ <;>
    exact h.elim (fun l => Or.inl ⟨_,l.2⟩) (fun r => Or.inr ⟨_,r.2⟩)

lemma excluded (a : Formula 0) :
    ((InTheoryR M a ∨ ¬ InTheoryR M a) → InTheoryR M (.or a a.neg)) ∧
    (evalTrue M envNil a → ¬ InTheoryRT M a → ¬ InTheoryRT M (.or a a.neg)) := by
  constructor
  · rintro (⟨x,h⟩|h)
    · refine ⟨P.pair P.tag0 x,?_⟩
      rw [Realizes,P.fst_pair,P.snd_pair]
      exact Or.inl ⟨rfl,h⟩
    · obtain ⟨x,hx⟩ := (negR M a).mpr h
      refine ⟨P.pair P.tag1 x,?_⟩
      rw [Realizes,P.fst_pair,P.snd_pair]
      exact Or.inr ⟨rfl,hx⟩
  · exact fun t h d => ((dp M a a.neg).2 d).elim h fun q => (negRT M a).mp q t

def model : RealizModel algebra where
  V := Bool
  Vtr := Unit
  inhab := ()
  proj _ := true
  atomTrue p v := (p = 0 ↔ v = true)
  atomReal p _ _ := p = 0
  atomRealRT p _ _ := p = 0
  atomRealRT_sound _ _ _ h := ⟨fun _ => rfl, fun _ => h⟩

def ct : Formula 0 := .all (.atom 0 0)
def missing : Formula 0 := .ex (.atom 1 0)

end OMA.Aux_mo_461078

open OMA.S_mo_461078 OMA.Aux_mo_461078

theorem OMA.solution : type_of% @OMA.S_mo_461078.main := by
  refine ⟨?_,fun _ M _ => extract M,fun _ M a => ⟨negR M a,negRT M a⟩,
    fun _ M => dp M,?_,fun _ M => excluded M,?_⟩
  · intro P M a h
    obtain ⟨x,hx⟩ := soundRealizes M h
    obtain ⟨y,hy⟩ := soundRealizesRT M h
    exact ⟨⟨x,hx _⟩,⟨y,hy _⟩⟩
  · intro P M a
    simp only [InTheoryR, InTheoryRT, Realizes, RealizesRT]
    constructor <;> rintro ⟨x,v,h⟩ <;> exact ⟨v,x,h⟩
  · have r : InTheoryR model ct := ⟨algebra.k,fun _ => rfl⟩
    have f : ¬ evalTrue model envNil ct := by
      intro h
      have q : (0 = (0 : Nat) ↔ false = true) := h false
      exact Bool.false_ne_true (q.mp rfl)
    have t : evalTrue model envNil missing := by
      refine ⟨false,?_⟩
      change (1 = (0 : Nat) ↔ false = true)
      simp
    have u : ¬ InTheoryRT model missing := by
      rintro ⟨x,h⟩
      obtain ⟨v,hv⟩ := h
      exact Nat.one_ne_zero hv
    exact ⟨algebra,model,ct,missing,r,fun h => (negR model ct).mp h r,
      (negRT model ct).mpr f,fun h => f (truth model ct h),t,(excluded model missing).2 t u⟩

