import OMAStatements.S_mo_450921
import Mathlib.Computability.RE
open OMA.S_mo_450921 Nat.Partrec Nat.Partrec.Code
namespace PostProof

open Primrec
abbrev L (x : ℕ) := x.unpair.1
abbrev R (x : ℕ) := x.unpair.2
lemma pl : Primrec L := fst.comp unpair
lemma pr : Primrec R := snd.comp unpair
lemma pp {α : Type} [Primcodable α] {f g : α → ℕ} (a : Primrec f) (b : Primrec g) :
    Primrec fun x => Nat.pair (f x) (g x) := Primrec₂.natPair.comp a b
lemma dec : Primrec ofNatCode := Primrec.ofNat Code
lemma enc (c : Code) : ofNatCode (Encodable.encode c) = c := Denumerable.ofNat_encode c

lemma iter {f : ℕ → ℕ} (hf : Primrec f) :
    Primrec₂ fun x n : ℕ => f^[n] x := by
  have h : Primrec₂ (fun (_ : ℕ) (p : ℕ × ℕ) => f p.2) :=
    hf.comp (snd.comp snd)
  apply (Primrec.nat_rec Primrec.id h).of_eq
  intro x n
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ← ih]

lemma pow : Primrec fun n : ℕ => 2 ^ n := by
  apply ((iter (nat_mul.comp Primrec.id (const 2))).comp (const 1) Primrec.id).of_eq
  intro n
  simp only [id_eq]
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ]

lemma bit : PrimrecRel fun x i : ℕ => x.testBit i = true := by
  apply (Primrec.eq.comp (nat_mod.comp (nat_div.comp fst (pow.comp snd)) (const 2))
    (const 1)).of_eq
  intro p
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]

lemma bound {x i : ℕ} (h : x.testBit i = true) : i < x := by
  by_contra! e
  have a : x < 2 ^ i := lt_of_le_of_lt e (Nat.lt_two_pow_self)
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt a] at h

def S : ℕ → (ℕ → Prop) → Prop
  | 0, P => PrimrecPred P
  | n+1, P => ∃ Q, S n Q ∧ ∀ x, P x ↔ ∃ y, ¬ Q (Nat.pair x y)

variable {n : ℕ} {P Q : ℕ → Prop}
lemma S.congr (h : S n P) (e : ∀ x, P x ↔ Q x) : S n Q :=
  (funext fun x => propext (e x) : P = Q) ▸ h

lemma S.pre (h : S n P) {f : ℕ → ℕ} (a : Primrec f) : S n fun x => P (f x) := by
  induction n generalizing P f with
  | zero => exact PrimrecPred.comp h a
  | succ n ih =>
    rw [S] at h ⊢
    obtain ⟨U,u,e⟩ := h
    exact ⟨_, ih u (pp (a.comp pl) pr), by simp [L,R,e]⟩

lemma base (h : PrimrecPred P) : S n P := by
  induction n generalizing P with
  | zero => exact h
  | succ n ih =>
    rw [S]
    exact ⟨_, ih (h.not.comp pl), by simp [L]⟩

lemma S.both (h : S n P) (g : S n Q) :
    S n (fun x => P x ∧ Q x) ∧ S n (fun x => P x ∨ Q x) := by
  induction n generalizing P Q with
  | zero => exact ⟨PrimrecPred.and h g, PrimrecPred.or h g⟩
  | succ n ih =>
    simp only [S] at h g ⊢
    obtain ⟨U,u,e⟩ := h
    obtain ⟨V,v,d⟩ := g
    obtain ⟨a,b⟩ := ih (u.pre (pp pl (pl.comp pr))) (v.pre (pp pl (pr.comp pr)))
    constructor
    · refine ⟨_, b, fun x => ?_⟩
      simp only [L,R,Nat.unpair_pair,e,d,not_or]
      exact ⟨fun ⟨⟨i,hi⟩,j,hj⟩ => ⟨Nat.pair i j, by simpa using And.intro hi hj⟩,
        fun ⟨y,h₁,h₂⟩ => ⟨⟨_,h₁⟩,_,h₂⟩⟩
    · refine ⟨_, a, fun x => ?_⟩
      simp only [L,R,Nat.unpair_pair,e,d,not_and_or]
      constructor
      · rintro (⟨i,hi⟩|⟨j,hj⟩)
        · exact ⟨Nat.pair i 0, Or.inl (by simpa using hi)⟩
        · exact ⟨Nat.pair 0 j, Or.inr (by simpa using hj)⟩
      · rintro ⟨y,h₁|h₂⟩
        · exact Or.inl ⟨_,h₁⟩
        · exact Or.inr ⟨_,h₂⟩

lemma S.ex (h : S (n+1) P) : S (n+1) fun x => ∃ y, P (Nat.pair x y) := by
  rw [S] at h ⊢
  obtain ⟨U,u,e⟩ := h
  refine ⟨_, u.pre (pp (pp pl (pl.comp pr)) (pr.comp pr)), fun x => ?_⟩
  simp only [L,R,Nat.unpair_pair,e]
  exact ⟨fun ⟨i,j,hij⟩ => ⟨Nat.pair i j, by simpa using hij⟩, fun ⟨_,a⟩ => ⟨_,_,a⟩⟩

lemma S.bex (h : S n P) {f : ℕ → ℕ} (a : Primrec f) :
    S n fun x => ∃ i < f x, P (Nat.pair x i) := by
  cases n with
  | zero =>
    have u : PrimrecRel fun i x => P (Nat.pair x i) := PrimrecPred.comp h (pp snd fst)
    exact u.exists_lt.comp a Primrec.id
  | succ n =>
    exact ((base (nat_lt.comp pr (a.comp pl)) |>.both h).1.ex).congr (by simp [L,R])

def entry (w i : ℕ) := L (R^[i] w)
lemma entries (f : ℕ → ℕ) (m : ℕ) : ∃ w, ∀ i < m, entry w i = f i := by
  induction m generalizing f with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨w,h⟩ := ih (fun i => f (i+1))
    refine ⟨Nat.pair (f 0) w, ?_⟩
    rintro (_|i) hi
    · simp [entry,L]
    · simpa [entry,Function.iterate_succ_apply,R] using h i (by omega)

lemma S.all (h : S n P) {f : ℕ → ℕ} (a : Primrec f) :
    S n fun x => ∀ i < f x, P (Nat.pair x i) := by
  induction n generalizing P f with
  | zero =>
    have u : PrimrecRel fun i x => P (Nat.pair x i) := PrimrecPred.comp h (pp snd fst)
    exact u.forall_lt.comp a Primrec.id
  | succ n ih =>
    rw [S] at h ⊢
    obtain ⟨U,u,e⟩ := h
    have v := u.pre (pp (pp (pl.comp pl) pr) (pl.comp ((iter pr).comp (pr.comp pl) pr)))
    refine ⟨_, v.bex (a.comp pl), fun x => ?_⟩
    simp only [L,R,Nat.unpair_pair,e,not_exists,not_and]
    constructor
    · intro H
      have t : ∀ i, ∃ y, i < f x → ¬ U (Nat.pair (Nat.pair x i) y) := by
        intro i
        by_cases k : i < f x
        · exact (H i k).imp fun _ b _ => b
        · exact ⟨0, fun b => (k b).elim⟩
      choose g hg using t
      obtain ⟨w,hw⟩ := entries g (f x)
      refine ⟨w, fun i hi => ?_⟩
      change ¬ U (Nat.pair (Nat.pair x i) (entry w i))
      rw [hw i hi]
      exact hg i hi
    · exact fun ⟨w,hw⟩ i hi => ⟨_,hw i hi⟩

lemma S.up (h : S n P) : S (n+1) P := by
  induction n generalizing P with
  | zero => exact base h
  | succ n ih =>
    rw [S] at h ⊢
    obtain ⟨U,u,e⟩ := h
    exact ⟨U,ih u,e⟩

lemma S.neg (h : S n P) : S (n+1) fun x => ¬ P x := by
  rw [S]
  exact ⟨_,h.pre pl,by simp [L]⟩

lemma total {f : ℕ → ℕ} (a : Computable f) : ∃ c : Code, ∀ x, c.eval x = Part.some (f x) := by
  obtain ⟨c,e⟩ := exists_code.mp (Partrec.nat_iff.mp a.partrec)
  exact ⟨c,fun x => by rw [e]; rfl⟩

lemma S.sigma {B : Set ℕ} (h : S n (fun x => x ∈ B)) : Sigma0Fin n B := by
  classical
  induction n generalizing B with
  | zero =>
    rw [S] at h
    obtain ⟨c,e⟩ := total (Primrec.ite h (const 0) (const 1)).to_comp
    rw [Sigma0Fin]
    exact ⟨c,fun x => ⟨fun a => by simp [e,a], fun a => by simp [e,a]⟩⟩
  | succ n ih =>
    rw [S] at h
    obtain ⟨U,u,e⟩ := h
    rw [Sigma0Fin]
    exact ⟨{x | ¬ U x}, ih (u.congr (by simp)), e⟩

lemma halt {c : ℕ → Code} {f : ℕ → ℕ} (a : Primrec c) (b : Primrec f) :
    S (n+1) fun x => ((c x).eval (f x)).Dom := by
  have p := primrec_evaln.comp ((pr.pair (a.comp pl)).pair (b.comp pl))
  apply (base (n := n+1) (Primrec.eq.comp (option_isSome.comp p) (const true))).ex.congr
  intro x
  simp only [L,R,Nat.unpair_pair, Option.isSome_iff_exists, Part.dom_iff_mem, evaln_complete]
  exact exists_comm

lemma valid {O : Set ℕ} (h : S n (fun x => x ∈ O)) :
    S (n+1) (OracleValid O) := by
  have aux {U : ℕ → Prop} (u : S (n+1) U) {f : ℕ → ℕ} (a : Primrec f) :
      S (n+1) fun t => ∀ q, (f t).testBit q = true → U q := by
    have d := (base (bit.comp (a.comp pl) pr).not).both (u.pre pr)
    apply (d.2.all a).congr
    intro t
    simp only [L,R,Nat.unpair_pair,← imp_iff_not_or]
    exact ⟨fun H q k => H q (bound k) k,fun H q _ => H q⟩
  exact ((aux h.up pl).both (aux h.neg pr)).1

lemma upper {O B : Set ℕ} (h : S n (fun x => x ∈ O)) (b : REIn O B) :
    S (n+1) fun x => x ∈ B := by
  obtain ⟨c,e⟩ := b
  apply (((valid h).pre pr).both (halt (const c) Primrec.id)).1.ex.congr
  intro x
  simpa [R] using (e x).symm

lemma search {F : ℕ → ℕ → Option ℕ} (a : Computable₂ F) :
    ∃ c : Code, ∀ x, (c.eval x).Dom ↔ ∃ k y, y ∈ F x k := by
  obtain ⟨c,e⟩ := exists_code.mp (Partrec.nat_iff.mp (Partrec.rfindOpt a))
  exact ⟨c,fun x => by rw [e]; exact Nat.rfindOpt_dom⟩

lemma machine {U : ℕ → ℕ → Prop} (a : PrimrecRel U) :
    ∃ c : Code, ∀ x, (c.eval x).Dom ↔ ∃ k, U x k := by
  classical
  have b : PrimrecPred (fun p : ℕ × ℕ => U p.1 p.2) := a
  obtain ⟨c,e⟩ := search (F := fun x k => if U x k then some 0 else none)
    (Primrec.ite b (const (some 0)) (const none)).to_comp
  refine ⟨c,fun x => (e x).trans ?_⟩
  apply exists_congr
  intro k
  by_cases h : U x k <;> simp [h]

lemma reduce {O B : Set ℕ} (h : REIn O B) :
    ∃ f : ℕ → ℕ, Primrec f ∧ ∀ x, x ∈ B ↔ f x ∈ turingJump O := by
  obtain ⟨c,e⟩ := h
  refine ⟨_, pp (const (Encodable.encode c)) Primrec.id, fun x => ?_⟩
  simpa [turingJump,enc] using e x

lemma back {O B : Set ℕ} {f : ℕ → ℕ} (a : Computable f)
    (e : ∀ x, x ∈ B ↔ f x ∈ turingJump O) : REIn O B := by
  have u := a.comp (pl.comp (fst : Primrec (Prod.fst : ℕ × ℕ → ℕ))).to_comp
  have v := dec.to_comp.comp (pl.to_comp.comp u)
  have w := Primrec₂.natPair.to_comp.comp (pr.to_comp.comp u) (pr.comp fst).to_comp
  obtain ⟨c,d⟩ := search (F := fun p k =>
      evaln k (ofNatCode (L (f (L p)))) (Nat.pair (R (f (L p))) (R p)))
    (primrec_evaln.to_comp.comp ((Computable.snd.pair v).pair w))
  refine ⟨c,fun x => (e x).trans ?_⟩
  change (∃ t, OracleValid O t ∧ _) ↔ _
  apply exists_congr
  intro t
  rw [d]
  simp only [L,R,Nat.unpair_pair, Part.dom_iff_mem, evaln_complete]
  exact and_congr_right fun _ => exists_comm

lemma jump (O : Set ℕ) : REIn O (turingJump O) :=
  back Computable.id (fun _ => Iff.rfl)

lemma negative {O B : Set ℕ} {f : ℕ → ℕ} (a : Primrec f)
    (e : ∀ x, x ∈ B ↔ ∃ y, f (Nat.pair x y) ∉ O) : REIn O B := by
  obtain ⟨c,d⟩ := machine (U := fun p y => (R (R p)).testBit (f (Nat.pair (L p) y)) = true)
    (bit.comp (pr.comp (pr.comp fst)) (a.comp (pp (pl.comp fst) snd)))
  refine ⟨c,fun x => (e x).trans ?_⟩
  simp only [d,L,R,Nat.unpair_pair]
  constructor
  · rintro ⟨y,h⟩
    refine ⟨Nat.pair 0 (2 ^ f (Nat.pair x y)), ?_, y, ?_⟩
    · simpa [OracleValid,Nat.testBit_two_pow] using h
    · simp
  · rintro ⟨t,h,y,k⟩
    exact ⟨y,h.2 _ k⟩

lemma first {A B : Set ℕ} (a : ComputableSet Aᶜ)
    (e : ∀ x, x ∈ B ↔ ∃ y, Nat.pair x y ∈ A) : REIn ∅ B := by
  obtain ⟨c,h⟩ := a
  have one (x : ℕ) : x ∈ A ↔ 1 ∈ c.eval x := by
    constructor
    · exact fun k => (h x).2 (by simpa using k)
    · intro k
      by_contra b
      exact Nat.zero_ne_one (Part.mem_unique ((h x).1 b) k)
  obtain ⟨d,u⟩ := machine (U := fun p z =>
      evaln (R z) c (Nat.pair (L p) (L z)) = some 1)
    (Primrec.eq.comp (primrec_evaln.comp (((pr.comp snd).pair (const c)).pair
      (pp (pl.comp fst) (pl.comp snd)))) (const (some 1)))
  refine ⟨d,fun x => (e x).trans ?_⟩
  simp only [one,evaln_complete,u,L,R,Nat.unpair_pair]
  constructor
  · rintro ⟨y,k,b⟩
    exact ⟨Nat.pair 0 0, by simp [OracleValid], Nat.pair y k, by simpa using b⟩
  · rintro ⟨_,_,z,b⟩
    exact ⟨z.unpair.1,z.unpair.2,b⟩

lemma lower {B : Set ℕ} (h : Sigma0Fin (n+1) B) : REIn (iterJump n) B := by
  induction n generalizing B with
  | zero =>
    rw [Sigma0Fin] at h
    obtain ⟨A,a,e⟩ := h
    rw [Sigma0Fin] at a
    exact first a e
  | succ n ih =>
    rw [Sigma0Fin] at h
    obtain ⟨A,a,e⟩ := h
    obtain ⟨f,u,v⟩ := reduce (ih a)
    rw [iterJump]
    apply negative u
    intro x
    simp [e,← v]

lemma level (n : ℕ) : S n fun x => x ∈ iterJump n := by
  induction n with
  | zero =>
    rw [S, iterJump]
    exact (Primrec.eq.comp (const (0 : ℕ)) (const 1)).of_eq (by simp)
  | succ n ih => exact upper ih (jump _)

lemma strict (O : Set ℕ) : ¬ REIn O (turingJump O)ᶜ := by
  intro h
  obtain ⟨f,u,e⟩ := reduce h
  have d : REIn O {x | Nat.pair x x ∉ turingJump O} :=
    back (u.comp (pp Primrec.id Primrec.id)).to_comp (fun x => e (Nat.pair x x))
  obtain ⟨c,v⟩ := d
  have b := v (Encodable.encode c)
  simp only [Set.mem_setOf_eq,turingJump,Nat.unpair_pair,enc] at b
  exact iff_not_self b.symm

lemma own (O : Set ℕ) : REIn O Oᶜ :=
  negative pl (by simp [L])

lemma finite (n : ℕ) : transJump (OrdNot.ofNat n) = iterJump n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [OrdNot.ofNat,transJump,iterJump,ih]

lemma limValid (f : ℕ → OrdNot) (a : Primrec fun n => (f n).code)
    (b : ∀ n, (f n).Valid) : ∃ e, (OrdNot.lim e f).Valid := by
  obtain ⟨c,h⟩ := total a.to_comp
  refine ⟨Encodable.encode c, ?_⟩
  rw [OrdNot.Valid]
  exact fun n => ⟨by rw [enc,h],b n⟩

lemma natCode : Primrec fun n => (OrdNot.ofNat n).code := by
  apply ((iter (pp (const 1) Primrec.id)).comp (const 0) Primrec.id).of_eq
  intro n
  simp only [id_eq]
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl

lemma natValid (n : ℕ) : (OrdNot.ofNat n).Valid := by
  induction n with
  | zero => trivial
  | succ n ih => exact ih

end PostProof

open PostProof

theorem OMA.solution : type_of% @OMA.S_mo_450921.main := by
  refine ⟨fun n B => ⟨lower, fun h => (upper (level n) h).sigma⟩, PostProof.finite, ?_, ?_⟩
  · intro a
    rw [transJump]
    refine ⟨jump _, fun B => ⟨?_, ?_⟩, own _, strict _⟩
    · intro h
      obtain ⟨f,u,e⟩ := reduce h
      exact ⟨f,u.to_comp,e⟩
    · rintro ⟨f,u,e⟩
      exact back u e
  · obtain ⟨e,h⟩ := limValid OrdNot.ofNat natCode natValid
    let w := OrdNot.lim e OrdNot.ofNat
    obtain ⟨d,k⟩ := limValid (fun _ => w) (Primrec.const w.code) (fun _ => h)
    exact ⟨w,OrdNot.lim d (fun _ => w),h,k,⟨e,OrdNot.ofNat,rfl,fun _ => rfl⟩,
      ⟨d,_,rfl⟩⟩
