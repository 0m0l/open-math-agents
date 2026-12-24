import OMAStatements.S_mo_451783
noncomputable section
open OMA.S_mo_451783

open Nat.Partrec Denumerable

theorem runO_plain (k : Code) (o : ℕ → ℕ) (x : ℕ) :
    runO (Nat.pair 0 (Encodable.encode k)) o x = Code.eval k x := by
  unfold runO
  simp only [Nat.unpair_pair, Denumerable.ofNat_encode]
  exact (Code.eval_eq_rfindOpt k x).symm

open Computable in
theorem runO_comp {α : Type} [Primcodable α] {e : α → ℕ} {o : α → ℕ → ℕ} {x : α → ℕ}
    (he : Computable e) (ho : Computable₂ o) (hx : Computable x) :
    Partrec fun a => runO (e a) (o a) (x a) := by
  have cp : Computable₂ Nat.pair := Primrec₂.pair.to_comp
  have hp : Computable₂ (fun a n => oraclePrefix (o a) n) := by
    apply Computable₂.mk
    exact Computable.nat_rec (h := fun (a : α × ℕ) (p : ℕ × ℕ) =>
      Nat.pair (o a.1 p.1) p.2) snd (Computable.const 0)
      (cp.comp (ho.comp (fst.comp fst) (fst.comp snd)) (snd.comp snd)).to₂
  have hc : Computable fun p : α × ℕ => ofNat Code (e p.1).unpair.2 :=
    (Computable.ofNat Code).comp (snd.comp (unpair.comp (he.comp fst)))
  have hl : Computable fun p : α × ℕ => p.2.unpair.2 := snd.comp (unpair.comp snd)
  have hu : Computable fun p : α × ℕ =>
      Code.evaln p.2.unpair.1 (ofNat Code (e p.1).unpair.2)
        (Nat.pair (x p.1) (Nat.pair p.2.unpair.2 (oraclePrefix (o p.1) p.2.unpair.2))) :=
    Code.primrec_evaln.to_comp.comp (((fst.comp (unpair.comp snd)).pair hc).pair
      (cp.comp (hx.comp fst) (cp.comp hl (hp.comp fst hl))))
  unfold runO
  apply Partrec.rfindOpt
  apply Computable₂.mk
  exact Computable.nat_casesOn (fst.comp (unpair.comp (he.comp fst)))
    (Code.primrec_evaln.to_comp.comp ((snd.pair hc).pair (hx.comp fst)))
    (hu.comp fst).to₂


open Nat.Partrec Denumerable

def hist (f : ℕ → ℕ × ℕ) (n : ℕ) : List (ℕ × ℕ) :=
  (List.range (n+1)).reverse.map f

private noncomputable def gateScan (k t : ℕ) (n : ℕ) : Option (List (ℕ × ℕ)) :=
  Nat.rec (motive := fun _ => Option (List (ℕ × ℕ))) (some [])
    (fun i xs => (Code.evaln t (ofNat Code k) i).bind fun y =>
      xs.map fun zs => Nat.unpair y :: zs) n

noncomputable def gate (test : List (ℕ × ℕ) → Bool) (k n t : ℕ) : Bool :=
  ((gateScan k t (n+1)).map test).getD false

section
variable {test : List (ℕ × ℕ) → Bool}

open Computable in
set_option maxHeartbeats 1000000 in
theorem gate_comp (ht : Computable test) :
    Computable fun p : ℕ × ℕ × ℕ => gate test p.1 p.2.1 p.2.2 := by
  unfold gate gateScan
  refine Computable.option_getD ?_ (Computable.const false)
  refine Computable.option_map ?_ (ht.comp snd).to₂
  refine Computable.nat_rec (h := fun (p : ℕ × ℕ × ℕ)
      (a : ℕ × Option (List (ℕ × ℕ))) =>
        (Code.evaln p.2.2 (Denumerable.ofNat Code p.1) a.1).bind fun y =>
          a.2.map fun zs => Nat.unpair y :: zs)
    (Computable.succ.comp (fst.comp snd)) (Computable.const (some [])) ?_
  apply Computable₂.mk
  refine Computable.option_bind ?_ ?_
  · exact Code.primrec_evaln.to_comp.comp
      (((snd.comp (snd.comp fst)).pair ((Computable.ofNat Code).comp (fst.comp fst))).pair
        (fst.comp snd))
  · apply Computable₂.mk
    exact Computable.option_map (snd.comp (snd.comp fst))
      (list_cons.comp (unpair.comp (snd.comp fst)) snd).to₂

private theorem gateScan_ok (k t n : ℕ) (f : ℕ → ℕ × ℕ)
    (h : ∀ i < n, Nat.pair (f i).1 (f i).2 ∈ Code.evaln t (ofNat Code k) i) :
    gateScan k t n = some ((List.range n).reverse.map f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have he : Code.evaln t (ofNat Code k) n = some (Nat.pair (f n).1 (f n).2) :=
      h n (Nat.lt_succ_self n)
    change ((Code.evaln t (ofNat Code k) n).bind fun y =>
      (gateScan k t n).map fun zs => Nat.unpair y :: zs) = _
    rw [he, ih (fun i hi => h i (Nat.lt_succ_of_lt hi))]
    simp [List.range_succ, Nat.unpair_pair]

private theorem gateScan_out (k t n : ℕ) (xs : List (ℕ × ℕ))
    (h : gateScan k t n = some xs) :
    ∃ f : ℕ → ℕ × ℕ, (∀ i < n, Nat.pair (f i).1 (f i).2 ∈
      Code.eval (ofNat Code k) i) ∧ xs = (List.range n).reverse.map f := by
  have hall : ∀ i < n, ∃ y, Code.evaln t (ofNat Code k) i = some y := by
    induction n generalizing xs with
    | zero => exact fun i hi => (Nat.not_lt_zero i hi).elim
    | succ m ih =>
      change ((Code.evaln t (ofNat Code k) m).bind fun y =>
        (gateScan k t m).map fun zs => Nat.unpair y :: zs) = _ at h
      cases he : Code.evaln t (ofNat Code k) m with
      | none => simp [he] at h
      | some y =>
        cases hs : gateScan k t m with
        | none => simp [he, hs] at h
        | some zs =>
          intro i hi
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi'|rfl
          · exact ih zs hs i hi'
          · exact ⟨y, he⟩
  let f := fun i => Nat.unpair ((Code.evaln t (ofNat Code k) i).getD 0)
  have H : ∀ i < n, Nat.pair (f i).1 (f i).2 ∈ Code.evaln t (ofNat Code k) i := by
    intro i hi
    obtain ⟨y, he⟩ := hall i hi
    simp [f, he, Nat.pair_unpair]
  exact ⟨f, fun i hi => Code.evaln_sound (H i hi),
    Option.some.inj (h.symm.trans (gateScan_ok k t n f H))⟩

theorem gate_iff (test : List (ℕ × ℕ) → Bool) (k n : ℕ) :
    (∃ t, gate test k n t = true) ↔ ∃ f : ℕ → ℕ × ℕ,
    (∀ i ≤ n, Nat.pair (f i).1 (f i).2 ∈ Code.eval (ofNat Code k) i) ∧
    test (hist f n) = true := by
  constructor
  · rintro ⟨t, ht⟩
    cases he : gateScan k t (n+1) with
    | none => simp [gate, he] at ht
    | some xs =>
      obtain ⟨f, hf, rfl⟩ := gateScan_out k t (n+1) xs he
      exact ⟨f, fun i hi => hf i (Nat.lt_succ_of_le hi), by simpa [gate, he, hist] using ht⟩
  · rintro ⟨f, hf, htest⟩
    have hb : ∃ t, ∀ i ≤ n, Nat.pair (f i).1 (f i).2 ∈ Code.evaln t (ofNat Code k) i := by
      clear htest
      induction n with
      | zero =>
        obtain ⟨t, ht⟩ := Code.evaln_complete.mp (hf 0 le_rfl)
        refine ⟨t, ?_⟩
        intro i hi
        simpa [Nat.eq_zero_of_le_zero hi] using ht
      | succ n ih =>
        obtain ⟨s, hs⟩ := ih fun i hi => hf i (Nat.le_succ_of_le hi)
        obtain ⟨t, ht⟩ := Code.evaln_complete.mp (hf (n+1) le_rfl)
        refine ⟨max s t, ?_⟩
        intro i hi
        rcases Nat.lt_or_eq_of_le hi with hi'|rfl
        · exact Code.evaln_mono (le_max_left _ _) (hs i (Nat.le_of_lt_succ hi'))
        · exact Code.evaln_mono (le_max_right _ _) ht
    obtain ⟨t, ht⟩ := hb
    refine ⟨t, ?_⟩
    unfold gate
    rw [gateScan_ok k t (n+1) f (fun i hi => ht i (Nat.le_of_lt_succ hi))]
    exact htest

theorem gate_stop (_ht : Computable test)
    (bad : ¬ ∃ f : ℕ → ℕ × ℕ, Computable f ∧ ∀ n, test (hist f n) = true)
    (k : ℕ) : ∃ n, ∀ t, gate test k n t ≠ true := by
  by_contra hno
  have h : ∀ n, ∃ t, gate test k n t = true := by
    intro n
    by_contra hn
    exact hno ⟨n, fun t ht => hn ⟨t, ht⟩⟩
  apply bad
  choose F hF htest using fun n => (gate_iff test k n).mp (h n)
  let g : ℕ → ℕ := fun i => Nat.pair (F i i).1 (F i i).2
  have hg : Computable g :=
    (Code.eval_part.comp (Computable.const (ofNat Code k)) Computable.id).of_eq_tot
      (fun i => hF i i le_rfl)
  refine ⟨fun i => Nat.unpair (g i), Computable.unpair.comp hg, ?_⟩
  intro n
  have he : hist (fun i => Nat.unpair (g i)) n = hist (F n) n := by
    unfold hist
    apply List.map_congr_left
    intro i hi
    have hin : i ≤ n := by simpa using hi
    have eq : g i = Nat.pair (F n i).1 (F n i).2 :=
      Part.mem_unique (hF i i le_rfl) (hF n i hin)
    rw [eq, Nat.unpair_pair]
  rw [he]
  exact htest n
end


noncomputable section
variable {L : Lang}

def leftH (xs : List (ℕ × ℕ)) : List ℕ :=
  List.recOn xs [] fun p ys zs => p.2 :: ys.length :: zs

def rightH (xs : List (ℕ × ℕ)) : List ℕ :=
  List.recOn xs [] fun p ys zs => ys.length :: p.1 :: zs

@[simp] theorem leftH_cons (p : ℕ × ℕ) (xs : List (ℕ × ℕ)) :
    leftH (p :: xs) = p.2 :: xs.length :: leftH xs := rfl

@[simp] theorem rightH_cons (p : ℕ × ℕ) (xs : List (ℕ × ℕ)) :
    rightH (p :: xs) = xs.length :: p.1 :: rightH xs := rfl

open Primrec in
theorem leftH_pr : Primrec leftH := by
  unfold leftH
  exact Primrec.list_rec .id (.const []) (Primrec.to₂ <|
    Primrec.list_cons.comp (snd.comp (fst.comp snd))
      (Primrec.list_cons.comp (list_length.comp (fst.comp (snd.comp snd)))
        (snd.comp (snd.comp snd))))

open Primrec in
theorem rightH_pr : Primrec rightH := by
  unfold rightH
  exact Primrec.list_rec .id (.const []) (Primrec.to₂ <|
    Primrec.list_cons.comp (list_length.comp (fst.comp (snd.comp snd)))
      (Primrec.list_cons.comp (fst.comp (fst.comp snd))
        (snd.comp (snd.comp snd))))

-- Every finite test is scheduled arbitrarily late. Index 2i names
-- (i,f(i)); 2i+1 names (g(i),i). Early out-of-range requests name position 0.
def reqD (n : ℕ) : ℕ × List ℕ :=
  (Encodable.decode (α := ℕ × List ℕ) (Nat.unpair (n - 1)).1).getD (0, [])

def argsD (n : ℕ) : List ℕ :=
  (reqD n).2.map fun i => 2 * n - 1 - i

def getDList (l is : List ℕ) := is.map fun i => (l[i]?).getD 0

def checkD (A B : Model L) (xs : List (ℕ × ℕ)) : Bool :=
  decide (A.rel (reqD xs.length).1 (getDList (leftH xs) (argsD xs.length)) =
          B.rel (reqD xs.length).1 (getDList (rightH xs) (argsD xs.length)))

open Primrec in
theorem reqD_pr : Primrec reqD :=
  option_getD.comp (Primrec.decode.comp (fst.comp
    (unpair.comp (nat_sub.comp Primrec.id (const 1))))) (const (0, []))

open Primrec in
theorem argsD_pr : Primrec argsD :=
  list_map (snd.comp reqD_pr) (to₂ <|
    nat_sub.comp (nat_sub.comp (nat_mul.comp (const 2) fst) (const 1)) snd)

open Primrec in
theorem getDList_pr : Primrec₂ getDList :=
  to₂ <| list_map snd (to₂ <| option_getD.comp (list_getElem?.comp (fst.comp fst) snd) (const 0))

open Primrec in
theorem checkD_comp (A B : Model L) : Computable (checkD A B) := by
  have hr : Primrec fun xs : List (ℕ × ℕ) => reqD xs.length := reqD_pr.comp list_length
  have ha : Primrec fun xs : List (ℕ × ℕ) => argsD xs.length := argsD_pr.comp list_length
  exact Primrec.eq.decide.to_comp.comp
    (A.comp.comp (fst.comp hr).to_comp (getDList_pr.comp leftH_pr ha).to_comp)
    (B.comp.comp (fst.comp hr).to_comp (getDList_pr.comp rightH_pr ha).to_comp)

theorem argsD_lt (n : ℕ) (h : 0 < n) : ∀ i ∈ argsD n, i < 2*n := by
  intro i hi
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
  omega

private theorem atD (f : ℕ → ℕ × ℕ) (x n : ℕ) (hx : x ≤ n) :
    (leftH (hist f n))[2*(n+1)-1-2*x]? = some x ∧
    (rightH (hist f n))[2*(n+1)-1-2*x]? = some (f x).1 ∧
    (leftH (hist f n))[2*(n+1)-1-(2*x+1)]? = some (f x).2 ∧
    (rightH (hist f n))[2*(n+1)-1-(2*x+1)]? = some x := by
  induction n with
  | zero =>
    have : x = 0 := by omega
    subst x
    exact ⟨rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    have hw : hist f (n+1) = f (n+1) :: hist f n := by
      unfold hist
      rw [List.range_succ]
      simp
    have hl : (hist f n).length = n+1 := by simp [hist]
    rw [hw, leftH_cons, rightH_cons, hl]
    by_cases eq : x = n+1
    · subst x
      rw [show 2*(n+1+1)-1-2*(n+1) = 1 by omega,
          show 2*(n+1+1)-1-(2*(n+1)+1) = 0 by omega]
      exact ⟨rfl, rfl, rfl, rfl⟩
    · rw [show 2*(n+1+1)-1-2*x = 2*(n+1)-1-2*x+2 by omega,
          show 2*(n+1+1)-1-(2*x+1) = 2*(n+1)-1-(2*x+1)+2 by omega]
      simpa only [List.getElem?_cons_succ] using ih (by omega)

set_option maxHeartbeats 1000000 in
theorem checkD_iso (A B : Model L) (f : ℕ → ℕ × ℕ) (hf : Computable f)
    (h : ∀ n, checkD A B (hist f n) = true) : Iso A B := by
  have late (r : ℕ) (is : List ℕ) (b : ℕ) : ∃ n ≥ b,
      A.rel r (is.map fun i => ((leftH (hist f n))[2*(n+1)-1-i]?).getD 0) =
      B.rel r (is.map fun i => ((rightH (hist f n))[2*(n+1)-1-i]?).getD 0) := by
    let n := Nat.pair (Encodable.encode (r,is)) b
    refine ⟨n, Nat.right_le_pair _ _, ?_⟩
    have hh := h n
    have hr : reqD (n+1) = (r,is) := by simp [reqD, n]
    have hl : (hist f n).length = n+1 := by simp [hist]
    simpa only [checkD, getDList, argsD, hr, hl, List.map_map, Function.comp_def,
      decide_eq_true_eq] using hh
  have back (x y : ℕ) : x = (f y).2 ↔ (f x).1 = y := by
    obtain ⟨n, hn, he⟩ := late 0 [2*x, 2*y+1] (max x y)
    obtain ⟨h₁, h₂, _, _⟩ := atD f x n (le_trans (le_max_left _ _) hn)
    obtain ⟨_, _, h₃, h₄⟩ := atD f y n (le_trans (le_max_right _ _) hn)
    simp only [List.map_cons, List.map_nil, h₁, h₂, h₃, h₄, Option.getD_some, Model.eqn] at he
    exact ⟨fun ha => of_decide_eq_true (he.symm.trans (decide_eq_true ha)),
           fun ha => of_decide_eq_true (he.trans (decide_eq_true ha))⟩
  refine ⟨fun i => (f i).1, fun i => (f i).2, Computable.fst.comp hf, Computable.snd.comp hf,
    fun x => ((back x (f x).1).mpr rfl).symm,
    fun y => (back (f y).2 y).mp rfl, ?_⟩
  intro r xs
  obtain ⟨n, hn, he⟩ := late r (xs.map (fun x => 2*x)) (xs.foldr max 0)
  have hb : ∀ x ∈ xs, x ≤ n := by
    suffices ∀ x ∈ xs, x ≤ xs.foldr max 0 from fun x hx => le_trans (this x hx) hn
    clear hn he
    induction xs with
    | nil => simp
    | cons a as ih =>
      intro x hx
      rw [List.foldr_cons]
      rcases List.mem_cons.mp hx with rfl|hx
      · exact le_max_left _ _
      · exact le_trans (ih x hx) (le_max_right _ _)
  rw [List.map_map, List.map_map] at he
  convert! he using 2
  · conv_lhs => rw [← List.map_id xs]
    apply List.map_congr_left
    intro x hx
    simp only [Function.comp_apply, (atD f x n (hb x hx)).1, Option.getD_some, id_eq]
  · apply List.map_congr_left
    intro x hx
    simp only [Function.comp_apply, (atD f x n (hb x hx)).2.1, Option.getD_some]

end


noncomputable section
variable {L : Lang}

theorem leftH_len (xs : List (ℕ × ℕ)) : (leftH xs).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [leftH_cons, List.length_cons, ih]; omega

theorem rightH_len (xs : List (ℕ × ℕ)) : (rightH xs).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [rightH_cons, List.length_cons, ih]; omega

private def usableD (L : Lang) (n : ℕ) : Bool :=
  cond (L.valid (reqD n).1) (decide ((argsD n).length = L.arity (reqD n).1)) false

private theorem usableD_iff (L : Lang) (n : ℕ) :
    usableD L n = true ↔ good L (reqD n).1 (argsD n) := by
  unfold usableD good
  cases L.valid (reqD n).1 <;> simp

private theorem args_bound (m : ℕ) (hm : 0 < m) : ∀ i ∈ argsD (m / 2), i < m := by
  intro i hi
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
  omega

def literal (A : Model L) (as : List ℕ) : ScottFrm :=
  let n := as.length / 2
  if usableD L n = true then
    ScottFrm.lit (reqD n).1 (argsD n) (A.rel (reqD n).1 (getDList as (argsD n)))
  else ScottFrm.lit 0 [0,0] true

theorem literal_next (A : Model L) (as : List ℕ) (d i : ℕ) :
    nextF (d, literal A as) i = (d,literal A as) := by
  unfold literal
  dsimp only
  split <;> rfl

private theorem rel_invalid (A : Model L) (r : ℕ) (is xs : List ℕ)
    (ha : ¬ good L r is) : A.rel r (getDList xs is) = false := by
  cases he : A.rel r (getDList xs is) with
  | false => rfl
  | true =>
    exfalso
    apply ha
    simpa only [good, getDList, List.length_map] using A.typed _ _ he

open Primrec in
theorem substArgs_pr :
    Primrec fun p : List ℕ × ℕ × List ℕ => substArgs p.1 p.2.1 p.2.2 := by
  unfold substArgs
  refine list_map (snd.comp snd) ?_
  apply Primrec₂.mk
  exact Primrec.ite (nat_lt.comp snd (fst.comp (snd.comp fst)))
    (Primrec₂.natPair.comp (const 0) snd)
    (Primrec₂.natPair.comp (const 1)
      (option_getD.comp (list_getElem?.comp (fst.comp fst)
        (nat_sub.comp snd (fst.comp (snd.comp fst)))) (const 0)))

open Computable in
private theorem usableD_comp (L : Lang) : Computable (usableD L) := by
  have hr := (Primrec.fst.comp reqD_pr).to_comp
  exact Computable.cond (L.cv.comp hr)
    (Primrec.eq.decide.to_comp.comp (list_length.comp argsD_pr.to_comp) (L.ca.comp hr))
    (Computable.const false)

open Computable in
theorem literal_label (A : Model L) :
    Computable fun p : List ℕ × List ℕ × ℕ => label p.2.1 p.2.2 (literal A p.1) := by
  have hn : Computable fun p : List ℕ × List ℕ × ℕ => p.1.length / 2 :=
    Primrec.nat_div.to_comp.comp (list_length.comp fst) (Computable.const 2)
  have hr := fst.comp (reqD_pr.to_comp.comp hn)
  have hi := argsD_pr.to_comp.comp hn
  have hb := A.comp.comp hr (getDList_pr.to_comp.comp fst hi)
  have hs (is : List ℕ × List ℕ × ℕ → List ℕ) (his : Computable is) :
      Computable fun p => substArgs p.2.1 p.2.2 (is p) :=
    substArgs_pr.to_comp.comp ((fst.comp snd).pair ((snd.comp snd).pair his))
  refine (Computable.cond ((usableD_comp L).comp hn)
    (Computable.encode.comp ((Computable.const 0).pair
      (hr.pair ((hs _ hi).pair hb))))
    (Computable.encode.comp ((Computable.const 0).pair
      ((Computable.const 0).pair ((hs _ (Computable.const [0,0])).pair
        (Computable.const true)))))).of_eq ?_
  intro p
  unfold literal
  dsimp only
  cases hu : usableD L (p.1.length / 2) <;> rfl

theorem literal_closed (A : Model L) (as : List ℕ) (h : 0 < as.length) :
    Closed L as.length (literal A as) := by
  unfold literal
  dsimp only
  split
  · rename_i hu
    exact ⟨(usableD_iff L _).mp hu, args_bound _ h⟩
  · exact ⟨⟨L.eq0.1, L.eq0.2.1.symm⟩, by simp [h]⟩

theorem literal_real (A B : Model L) (xs : List (ℕ × ℕ)) (_h : 0 < xs.length) (e : ℕ) :
    RealizesF B (literal A (leftH xs)) (rightH xs) e ↔ checkD A B xs = true := by
  unfold literal checkD
  dsimp only
  rw [leftH_len, show 2 * xs.length / 2 = xs.length by omega, decide_eq_true_eq]
  split
  · rw [RealizesF]
    exact eq_comm
  · rename_i hu
    have hn := mt (usableD_iff L _).mpr hu
    rw [rel_invalid A _ _ _ hn, rel_invalid B _ _ _ hn]
    simp [RealizesF, Model.eqn]

theorem literal_pos (A B : Model L) (f : ℕ → ℕ)
    (hf : ∀ r xs, A.rel r xs = B.rel r (xs.map f)) (as : List ℕ)
    (h : 0 < as.length) (e : ℕ) : RealizesF B (literal A as) (as.map f) e := by
  have hg : getDList (as.map f) (argsD (as.length / 2)) =
      (getDList as (argsD (as.length / 2))).map f := by
    unfold getDList
    rw [List.map_map]
    apply List.map_congr_left
    intro i hi
    have hl := args_bound _ h i hi
    simp [List.getElem?_map, List.getElem?_eq_getElem hl]
  unfold literal
  dsimp only
  split
  · rw [RealizesF, hf, ← hg]
    rfl
  · simp [RealizesF, Model.eqn]

end


open Nat.Partrec Denumerable

/-- The pending conjunction contains its own continuation in the zero column.
    Its other columns check literals and require no computation. -/
theorem strategy (f g : ℕ → ℕ) (hf : Computable f) (hg : Computable g) :
    ∃ (s u : ℕ → ℕ), Computable s ∧
      (∀ n x, Nat.pair (u n) (g x) ∈ Code.eval (ofNat Code (s n).unpair.1) x) ∧
      (∀ n, (s n).unpair.2 = f n) ∧
      (∀ n (o : ℕ → ℕ) t, s (n+1) ∈ runO (u n) o (Nat.pair 0 t)) ∧
      (∀ n (o : ℕ → ℕ) j t, 0 ∈ runO (u n) o (Nat.pair (j+1) t)) := by
  let q (z : ℕ) := Nat.pair z.unpair.1 (g z.unpair.2)
  have hp : Computable₂ Nat.pair := Primrec₂.natPair.to_comp
  have hc : Computable₂ Code.curry := Code.primrec₂_curry.to_comp
  have hq : Computable q :=
    hp.comp (Computable.fst.comp Computable.unpair)
      (hg.comp (Computable.snd.comp Computable.unpair))
  obtain ⟨b, hb⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hq.partrec)
  have hb' : ∀ a x, Code.eval (Code.curry b a) x = Part.some (Nat.pair a (g x)) := by
    intro a x
    rw [Code.eval_curry, hb]
    change Part.some (q (Nat.pair a x)) = _
    simp only [q, Nat.unpair_pair]
  let u (c : Code) (n : ℕ) := Nat.pair 0 (Encodable.encode (Code.curry c n))
  let s (c : Code) (n : ℕ) :=
    Nat.pair (Encodable.encode (Code.curry b (u c n))) (f n)
  have hu : Computable₂ u :=
    (hp.comp (Computable.const 0) (Computable.encode.comp (hc.comp
      Computable.fst Computable.snd))).to₂
  have hs : Computable₂ s :=
    (hp.comp (Computable.encode.comp (hc.comp (Computable.const b)
      (hu.comp Computable.fst Computable.snd))) (hf.comp Computable.snd)).to₂
  let r (c : Code) (z : ℕ) := Nat.casesOn (motive := fun _ => ℕ)
    z.unpair.2.unpair.1 (s c (z.unpair.1 + 1)) (fun _ => 0)
  have hr : Computable₂ r := by
    apply Computable₂.mk
    exact Computable.nat_casesOn
      (Computable.fst.comp (Computable.unpair.comp (Computable.snd.comp
        (Computable.unpair.comp Computable.snd))))
      (hs.comp Computable.fst (Computable.succ.comp
        (Computable.fst.comp (Computable.unpair.comp Computable.snd))))
      (Computable.const 0).to₂
  obtain ⟨c, hfix⟩ := Code.fixed_point₂ hr.partrec₂
  have hrun : ∀ n o x, runO (u c n) o x = Part.some (r c (Nat.pair n x)) := by
    intro n o x
    unfold u
    rw [runO_plain, Code.eval_curry, hfix]
    rfl
  refine ⟨s c, u c, hs.comp (Computable.const c) Computable.id, ?_, ?_, ?_, ?_⟩
  · intro n x
    simp only [s, Nat.unpair_pair, Denumerable.ofNat_encode, hb', Part.mem_some_iff]
  · intro n
    simp only [s, Nat.unpair_pair]
  · intro n o t
    rw [hrun, Part.mem_some_iff]
    simp [r, Nat.unpair_pair]
  · intro n o j t
    rw [hrun, Part.mem_some_iff]
    simp [r, Nat.unpair_pair]


open Nat.Partrec Denumerable

/- 由根分支编号生成模拟该分支的普通程序。程序在第 n 步输出后才
搜索第 n 个时间界，因而用 Kleene 递归定理选取自身编号不会循环等待。 -/
open Computable in
set_option maxHeartbeats 1000000 in
theorem diagonal {S : Type} [Primcodable S]
    (test : List (ℕ × ℕ) → Bool) (ht : Computable test)
    (bad : ¬ ∃ f : ℕ → ℕ × ℕ, Computable f ∧ ∀ n, test (hist f n) = true)
    (init : ℕ → Part S) (step : ℕ → ℕ → S → ℕ → Part S)
    (out : ℕ → ℕ → S → Part (ℕ × ℕ))
    (hi : Partrec init)
    (hs : Partrec fun p : ℕ × ℕ × S × ℕ => step p.1 p.2.1 p.2.2.1 p.2.2.2)
    (ho : Partrec fun p : ℕ × ℕ × S => out p.1 p.2.1 p.2.2)
    (P : ℕ → ℕ → S → List (ℕ × ℕ) → Prop)
    (h0 : ∀ k, ∃ s ∈ init k, P k 0 s [])
    (h1 : ∀ k n s xs, P k n s xs → ∃ y ∈ out k n s, test (y :: xs) = true ∧
      ∀ t, gate test k n t = true → ∃ s' ∈ step k n s t, P k (n+1) s' (y :: xs)) :
    False := by
  let wait (k n : ℕ) := Nat.rfind (gate test k n)
  have hw : Partrec₂ wait := by
    unfold wait
    apply Partrec.rfind
    exact ((gate_comp ht).comp
      ((fst.comp fst).pair ((snd.comp fst).pair snd))).to₂.partrec₂
  let advance (k : ℕ) (q : ℕ × S) : Part S :=
    (wait k q.1).bind (step k q.1 q.2)
  have ha : Partrec₂ advance := by
    unfold advance Partrec₂
    exact (hw.comp fst (fst.comp snd)).bind (hs.comp
      ((fst.comp fst).pair ((fst.comp (snd.comp fst)).pair
        ((snd.comp (snd.comp fst)).pair snd)))).to₂
  let states (k n : ℕ) : Part S :=
    Nat.rec (motive := fun _ => Part S) (init k)
      (fun i r => r.bind fun s => advance k (i,s)) n
  have hstates : Partrec₂ states :=
    Partrec.nat_rec (h := fun p : ℕ × ℕ => advance p.1)
      snd (hi.comp fst) (ha.comp (fst.comp fst) snd).to₂
  let prog (c : Code) (n : ℕ) : Part ℕ :=
    (states (Encodable.encode c) n).bind fun s =>
      (out (Encodable.encode c) n s).map fun y => Nat.pair y.1 y.2
  have hprog : Partrec₂ prog := by
    unfold prog Partrec₂
    exact (hstates.comp (Computable.encode.comp fst) snd).bind
      ((ho.comp ((Computable.encode.comp (fst.comp fst)).pair
        ((snd.comp fst).pair snd))).map
        (Primrec₂.pair.to_comp.comp (fst.comp snd) (snd.comp snd)).to₂).to₂
  obtain ⟨c,hc⟩ := Code.fixed_point₂ hprog
  let k := Encodable.encode c
  have hk : ofNat Code k = c := Denumerable.ofNat_encode c
  have H : ∀ n, ∃ s ∈ states k n, ∃ f : ℕ → ℕ × ℕ,
      P k n s ((List.range n).reverse.map f) ∧
      ∀ i < n, Nat.pair (f i).1 (f i).2 ∈ Code.eval (ofNat Code k) i := by
    intro n
    induction n with
    | zero =>
      obtain ⟨s,hs',hP⟩ := h0 k
      exact ⟨s, hs', fun _ => (0,0), hP, fun i hi' => (Nat.not_lt_zero i hi').elim⟩
    | succ n ih =>
      obtain ⟨s,hs',f,hP,hf⟩ := ih
      obtain ⟨y,hy,hytest,hnext⟩ := h1 _ _ _ _ hP
      have he : Nat.pair y.1 y.2 ∈ Code.eval (ofNat Code k) n := by
        rw [hk, hc]
        exact Part.mem_bind hs' (Part.mem_map (fun z : ℕ × ℕ => Nat.pair z.1 z.2) hy)
      let g := fun i => if i = n then y else f i
      have hg : ∀ i ≤ n, Nat.pair (g i).1 (g i).2 ∈ Code.eval (ofNat Code k) i := by
        intro i hi'
        rcases Nat.lt_or_eq_of_le hi' with hlt|rfl
        · simpa [g, Nat.ne_of_lt hlt] using hf i hlt
        · simpa [g] using he
      have hh : hist g n = y :: (List.range n).reverse.map f := by
        unfold hist
        rw [List.range_succ, List.reverse_append, List.map_append]
        have hh' : (List.range n).reverse.map g = (List.range n).reverse.map f := by
          apply List.map_congr_left
          intro i hi'
          exact if_neg (Nat.ne_of_lt (List.mem_range.mp (List.mem_reverse.mp hi')))
        rw [hh']
        simp [g]
      obtain ⟨u,hu⟩ := (gate_iff test k n).mpr ⟨g,hg, by rw [hh]; exact hytest⟩
      obtain ⟨t,ht',_⟩ := Nat.rfind_min' (p := gate test k n) hu
      have hgt : gate test k n t = true := (Nat.rfind_spec ht').snd
      obtain ⟨s',hss,hPs⟩ := hnext t hgt
      refine ⟨s', ?_, g, ?_, fun i hi' => hg i (Nat.le_of_lt_succ hi')⟩
      · exact Part.mem_bind hs' (Part.mem_bind ht' hss)
      · change P k (n+1) s' (hist g n)
        rw [hh]
        exact hPs
  obtain ⟨n,hn⟩ := gate_stop ht bad k
  obtain ⟨s,hs',_⟩ := H (n+1)
  have hstate : s ∈ (states k n).bind (fun s₀ => advance k (n,s₀)) := hs'
  obtain ⟨s₀,_,hadv⟩ := Part.mem_bind_iff.mp hstate
  have he : s ∈ (wait k n).bind (step k n s₀) := hadv
  obtain ⟨t,ht',_⟩ := Part.mem_bind_iff.mp he
  exact hn t (Nat.rfind_spec ht').snd



open Computable in
theorem iterate_comp {S : Type} [Primcodable S] (step : S → ℕ → S)
    (hs : Computable₂ step) :
    Computable₂ fun (s : S) (xs : List ℕ) => xs.foldl step s := by
  let H (p : S × List ℕ) (a : ℕ × S) := step a.2 ((p.2[a.1]?).getD 0)
  have hH : Computable₂ H := by
    apply Computable₂.mk
    exact hs.comp (snd.comp snd)
      (Computable.option_getD (Computable.list_getElem?.comp (snd.comp fst) (fst.comp snd))
        (Computable.const 0))
  apply Computable₂.mk
  refine (Computable.nat_rec (list_length.comp snd) fst hH).of_eq ?_
  intro p
  have h : ∀ i ≤ p.2.length,
      Nat.rec (motive := fun _ => S) p.1 (fun j z => H p (j, z)) i =
        (p.2.take i).foldl step p.1 := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      have hlt : i < p.2.length := hi
      rw [← List.take_concat_get' p.2 i hlt, List.foldl_append]
      change step (Nat.rec (motive := fun _ => S) p.1 (fun j z => H p (j, z)) i)
        ((p.2[i]?).getD 0) = _
      rw [ih (Nat.le_of_lt hlt), List.getElem?_eq_getElem hlt]
      rfl
  simpa using h p.2.length le_rfl


section
variable {L : Lang}

abbrev Machine := ℕ × ℕ × ℕ × ℕ × List ℕ

def tick (test : List (ℕ × ℕ) → Bool) (s : Machine) (i : ℕ) : Machine :=
  let d := s.2.1
  let k := s.2.2.1
  let n := s.2.2.2.1
  let as := s.2.2.2.2
  if s.1 = 0 then (1,d,i,0,[])
  else if s.1 = 1 then (2,d+1,k,n,as)
  else if s.1 = 2 then (3,d+1,k,n,as)
  else if s.1 = 3 then (4,d,k,n,i::n::as)
  else if s.1 = 4 then
    if i.unpair.1 = 0 then
      if gate test k n i.unpair.2 = true then (1,d,k,n+1,as) else (6,d,k,n,as)
    else (5,d,k,n,as)
  else s

def readM (A : Model L) (env : List ℕ) (s : Machine) : ℕ :=
  if s.1 = 0 then tagF 3 (Encodable.encode (none : Option ℕ))
  else if s.1 = 1 then tagF 1 0
  else if s.1 = 2 then tagF 2 0
  else if s.1 = 3 then tagF 4 (Encodable.encode (none : Option ℕ))
  else if s.1 = 4 then tagF 3 (Encodable.encode (none : Option ℕ))
  else if s.1 = 5 then label env s.2.1 (literal A s.2.2.2.2)
  else tagF 3 (Encodable.encode (some 0 : Option ℕ))

def queryM (A B : Model L) (s : Machine) (env : List ℕ) (x : ℕ) : ℕ :=
  readM A env (((Encodable.decode (α := List ℕ) x).getD []).foldl (tick (checkD A B)) s)

private theorem mIf {X Y : Type} [Primcodable X] [Primcodable Y]
    {a : X → ℕ} (ha : Computable a) (j : ℕ) {f g : X → Y}
    (hf : Computable f) (hg : Computable g) :
    Computable fun x => if a x = j then f x else g x := by
  refine (Computable.cond
    (Primrec.eq.decide.to_comp.comp ha (Computable.const j)) hf hg).of_eq ?_
  intro x
  by_cases h : a x = j <;> simp [h]

private theorem mBool {X Y : Type} [Primcodable X] [Primcodable Y]
    {a : X → Bool} (ha : Computable a) {f g : X → Y}
    (hf : Computable f) (hg : Computable g) :
    Computable fun x => if a x = true then f x else g x := by
  refine (Computable.cond ha hf hg).of_eq ?_
  intro x
  cases a x <;> rfl

open Computable in
private theorem tick_comp {test : List (ℕ × ℕ) → Bool} (ht : Computable test) :
    Computable₂ (tick test) := by
  have hs : Computable fun p : Machine × ℕ => p.1 := fst
  have hi : Computable fun p : Machine × ℕ => p.2 := snd
  have hz := fst.comp hs
  have hd := fst.comp (snd.comp hs)
  have hk := fst.comp (snd.comp (snd.comp hs))
  have hn := fst.comp (snd.comp (snd.comp (snd.comp hs)))
  have ha := snd.comp (snd.comp (snd.comp (snd.comp hs)))
  have hr := hk.pair (hn.pair ha)
  have hu := unpair.comp hi
  have hgate := (gate_comp ht).comp (hk.pair (hn.pair (snd.comp hu)))
  apply Computable₂.mk
  exact mIf hz 0 ((Computable.const 1).pair (hd.pair (hi.pair (Computable.const (0,[])))))
    (mIf hz 1 ((Computable.const 2).pair ((Computable.succ.comp hd).pair hr))
    (mIf hz 2 ((Computable.const 3).pair ((Computable.succ.comp hd).pair hr))
    (mIf hz 3 ((Computable.const 4).pair (hd.pair (hk.pair
      (hn.pair (list_cons.comp hi (list_cons.comp hn ha))))))
    (mIf hz 4 (mIf (fst.comp hu) 0
      (mBool hgate
        ((Computable.const 1).pair (hd.pair (hk.pair ((Computable.succ.comp hn).pair ha))))
        ((Computable.const 6).pair (hd.pair hr)))
      ((Computable.const 5).pair (hd.pair hr))) hs))))

open Computable in
private theorem readM_comp (A : Model L) : Computable₂ (readM A) := by
  have hs : Computable fun p : List ℕ × Machine => p.2 := snd
  have hz := fst.comp hs
  have hd := fst.comp (snd.comp hs)
  have ha := snd.comp (snd.comp (snd.comp (snd.comp hs)))
  have hl := (literal_label A).comp (ha.pair (fst.pair hd))
  apply Computable₂.mk
  exact mIf hz 0 (Computable.const (tagF 3 (Encodable.encode (none : Option ℕ))))
    (mIf hz 1 (Computable.const (tagF 1 0))
    (mIf hz 2 (Computable.const (tagF 2 0))
    (mIf hz 3 (Computable.const (tagF 4 (Encodable.encode (none : Option ℕ))))
    (mIf hz 4 (Computable.const (tagF 3 (Encodable.encode (none : Option ℕ))))
    (mIf hz 5 hl (Computable.const (tagF 3 (Encodable.encode (some 0 : Option ℕ)))))))))

open Computable in
theorem queryM_comp (A B : Model L) :
    Computable fun p : Machine × List ℕ × ℕ => queryM A B p.1 p.2.1 p.2.2 :=
  (readM_comp A).comp (fst.comp snd)
    ((iterate_comp _ (tick_comp (checkD_comp A B))).comp fst
      (Computable.option_getD (Computable.decode.comp (snd.comp snd)) (Computable.const [])))
end


section Game
variable {L : Lang} {A B : Model L}

theorem failsD (h : ¬ Iso A B) :
    ¬ ∃ f : ℕ → ℕ × ℕ, Computable f ∧ ∀ n, checkD A B (hist f n) = true :=
  fun ⟨f,hf,hc⟩ => h (checkD_iso A B f hf hc)

def stopAt (h : ¬ Iso A B) (k : ℕ) :=
  Classical.choose (gate_stop (checkD_comp A B) (failsD h) k)

theorem earlier (h : ¬ Iso A B) {k n t : ℕ} (hn : n ≤ stopAt h k)
    (ht : gate (checkD A B) k n t = true) : n+1 ≤ stopAt h k := by
  have he : n ≠ stopAt h k := by
    intro e
    rw [e] at ht
    exact Classical.choose_spec (gate_stop (checkD_comp A B) (failsD h) k) t ht
  omega

def doneF := ScottFrm.con (some 0) (fun _ => .lit 0 [] true)

/-- Only the syntax is cut off at a nonuniform bound. On every reachable
node the local bounded test alone determines the next constructor. -/
def play (h : ¬ Iso A B) (k n : ℕ) (as : List ℕ) : ScottFrm :=
  if hn : n ≤ stopAt h k then
    .ex (.all (.dis none fun a => .con none fun i =>
      if i.unpair.1 = 0 then
        if ht : gate (checkD A B) k n i.unpair.2 = true then
          play h k (n+1) (a :: n :: as)
        else doneF
      else literal A (a :: n :: as)))
  else doneF
termination_by stopAt h k + 1 - n
decreasing_by
  have := earlier h hn ht
  omega

def columnF (h : ¬ Iso A B) (k n : ℕ) (as : List ℕ) (i : ℕ) : ScottFrm :=
  if i.unpair.1 = 0 then
    if gate (checkD A B) k n i.unpair.2 = true then play h k (n+1) as else doneF
  else literal A as

def blockF (h : ¬ Iso A B) (k n : ℕ) (as : List ℕ) : ScottFrm :=
  .con none (columnF h k n as)

def chooseF (h : ¬ Iso A B) (k n : ℕ) (as : List ℕ) : ScottFrm :=
  .dis none fun a => blockF h k n (a :: n :: as)

def rootF (h : ¬ Iso A B) := ScottFrm.con none fun k => play h k 0 []

theorem play_eq (h : ¬ Iso A B) (k n : ℕ) (as : List ℕ) (hn : n ≤ stopAt h k) :
    play h k n as = .ex (.all (chooseF h k n as)) := by
  rw [play, dif_pos hn]
  simp only [chooseF, blockF, dite_eq_ite]
  rfl

theorem done_closed (L : Lang) (d : ℕ) : Closed L d doneF := by
  simp [doneF, Closed, inside]

theorem done_real (C : Model L) (env : List ℕ) (e : ℕ) : RealizesF C doneF env e := by
  simp [doneF, RealizesF, inside]

theorem play_closed (h : ¬ Iso A B) (k n : ℕ) (as : List ℕ) (hn : n ≤ stopAt h k) :
    Closed L as.length (play h k n as) := by
  rw [play_eq h k n as hn, Closed, Closed, chooseF, Closed]
  intro a _
  rw [blockF, Closed]
  intro i hi
  unfold columnF
  split
  · split
    · rename_i ht
      exact play_closed h k (n+1) (a :: n :: as) (earlier h hn ht)
    · exact done_closed _ _
  · exact literal_closed A (a :: n :: as) (by simp)
termination_by stopAt h k + 1 - n
decreasing_by rename_i ht; have := earlier h hn ht; omega

set_option maxHeartbeats 1000000 in
theorem root_pos (h : ¬ Iso A B) (C : Model L) (hc : Iso A C) :
    ∃ e, RealizesF C (rootF h) [] e := by
  obtain ⟨f,g,hf,hg,_,hfg,hrel⟩ := hc
  obtain ⟨s,u,_,hmove,hy,hgo,hat⟩ := strategy f g hf hg
  have win (k n : ℕ) (as : List ℕ) (hn : n ≤ stopAt h k) :
      RealizesF C (play h k n as) (as.map f) (s n) := by
    generalize he : stopAt h k - n = m
    induction m generalizing n as with
    | _ =>
      rw [play_eq h k n as hn, RealizesF, hy, RealizesF]
      intro x
      refine ⟨_, hmove n x, ?_⟩
      rw [chooseF, RealizesF, Nat.unpair_pair]
      refine ⟨by simp [inside], ?_⟩
      rw [blockF, RealizesF]
      intro i hi
      obtain ⟨j,t,rfl⟩ : ∃ j t, i = Nat.pair j t := ⟨_,_,(Nat.pair_unpair i).symm⟩
      cases j with
      | zero =>
        refine ⟨_, hgo n _ t, ?_⟩
        simp only [columnF, Nat.unpair_pair, if_true]
        split
        · rename_i ht
          have hn' := earlier h hn ht
          first
          | omega
          | rename_i m ih
            simpa only [List.map_cons, hfg x] using ih (n+1) (g x :: n :: as) hn' (by omega)
        · exact done_real _ _ _
      | succ j =>
        refine ⟨_, hat n _ j t, ?_⟩
        simp only [columnF, Nat.unpair_pair, Nat.succ_ne_zero, if_false]
        simpa only [List.map_cons, hfg x] using
          literal_pos A C f hrel (g x :: n :: as) (by simp) 0
  refine ⟨Nat.pair 0 (Encodable.encode (Code.const (s 0))), ?_⟩
  rw [rootF, RealizesF]
  intro k _
  exact ⟨s 0, by rw [runO_plain, Code.eval_const]; exact Part.mem_some _, win k 0 [] (Nat.zero_le _)⟩

end Game


section View
variable {L : Lang} {A B : Model L}
inductive Tracks (h : ¬ Iso A B) : Machine → ℕ × ScottFrm → Prop where
 | root : Tracks h (0,0,0,0,[]) (0,rootF h)
 | start (d k n as) (hn : n ≤ stopAt h k) :
     Tracks h (1,d,k,n,as) (d,play h k n as)
 | ask (d k n as) (hn : n ≤ stopAt h k) :
     Tracks h (2,d,k,n,as) (d,.all (chooseF h k n as))
 | pick (d k n as) (hn : n ≤ stopAt h k) :
     Tracks h (3,d,k,n,as) (d,chooseF h k n as)
 | block (d k n as) (hn : n ≤ stopAt h k) :
     Tracks h (4,d,k,n,as) (d,blockF h k n as)
 | atom (d k n as) : Tracks h (5,d,k,n,as) (d,literal A as)
 | stop (d k n as) : Tracks h (6,d,k,n,as) (d,doneF)

variable {h : ¬ Iso A B} {s : Machine} {z : ℕ × ScottFrm}

set_option maxHeartbeats 1000000 in
theorem tracks_step (hs : Tracks h s z) (i : ℕ) :
    Tracks h (tick (checkD A B) s i) (nextF z i) := by
  cases hs with
  | root =>
    simp [tick, nextF, rootF, inside]
    exact .start _ _ _ _ (Nat.zero_le _)
  | start d k n as hn =>
    rw [play_eq h k n as hn]
    exact .ask _ _ _ _ hn
  | ask d k n as hn => exact .pick _ _ _ _ hn
  | pick d k n as hn =>
    simp [tick, nextF, chooseF, inside]
    exact .block _ _ _ _ hn
  | block d k n as hn =>
    simp [tick, nextF, blockF, inside, columnF]
    split
    · split
      · rename_i ht
        exact .start _ _ _ _ (earlier h hn ht)
      · exact .stop _ _ _ _
    · exact .atom _ _ _ _
  | atom d k n as =>
    rw [literal_next]
    exact .atom _ _ _ _
  | stop d k n as =>
    simp [tick, nextF, doneF, inside]
    exact .stop _ _ _ _

theorem tracks_label (hs : Tracks h s z) (env : List ℕ) :
    readM A env s = label env z.1 z.2 := by
  cases hs with
  | start d k n as hn => rw [play_eq h k n as hn]; rfl
  | _ => rfl

theorem tracks_oracle {p : ScottFrm} (hs : Tracks h s (0,p)) (env : List ℕ) :
    queryM A B s env = oracleF p env := by
  have walk (xs : List ℕ) (u : Machine) (v : ℕ × ScottFrm) (hv : Tracks h u v) :
      Tracks h (xs.foldl (tick (checkD A B)) u) (xs.foldl nextF v) := by
    induction xs generalizing u v with
    | nil => exact hv
    | cons i xs ih => exact ih _ _ (tracks_step hv i)
  funext x
  exact tracks_label (walk ((Encodable.decode (α := List ℕ) x).getD []) _ _ hs) env

end View


section Moves
open Nat.Partrec Denumerable Computable
variable {L : Lang}

abbrev MoveState := ℕ × List (ℕ × ℕ)

def initM (A B : Model L) (e k : ℕ) : Part MoveState :=
  (runO e (queryM A B (0,0,0,0,[]) []) k).map fun a => (a,[])

def outM (_k n : ℕ) (s : MoveState) : Part (ℕ × ℕ) :=
  (Code.eval (ofNat Code s.1.unpair.1) n).map fun z => (s.1.unpair.2,z.unpair.2)

def stepM (A B : Model L) (k n : ℕ) (s : MoveState) (t : ℕ) : Part MoveState :=
  (Code.eval (ofNat Code s.1.unpair.1) n).bind fun z =>
    let xs := (s.1.unpair.2,z.unpair.2) :: s.2
    (runO z.unpair.1 (queryM A B (4,0,k,n,leftH xs) (rightH xs))
      (Nat.pair 0 t)).map fun a => (a,xs)

theorem initM_pr (A B : Model L) (e : ℕ) : Partrec (initM A B e) := by
  have ho : Computable₂ (fun (_ : ℕ) x => queryM A B (0,0,0,0,[]) [] x) :=
    ((queryM_comp A B).comp ((Computable.const (0,0,0,0,[])).pair
      ((Computable.const []).pair snd))).to₂
  exact (runO_comp (Computable.const e) ho Computable.id).map
    (snd.pair (Computable.const ([] : List (ℕ × ℕ)))).to₂

theorem outM_pr : Partrec fun p : ℕ × ℕ × MoveState => outM p.1 p.2.1 p.2.2 := by
  have hu : Computable fun p : ℕ × ℕ × MoveState => p.2.2.1.unpair :=
    unpair.comp (fst.comp (snd.comp snd))
  exact (Code.eval_part.comp ((Computable.ofNat Code).comp (fst.comp hu))
    (fst.comp snd)).map ((snd.comp (hu.comp fst)).pair (snd.comp (unpair.comp snd))).to₂

theorem stepM_pr (A B : Model L) :
    Partrec fun p : ℕ × ℕ × MoveState × ℕ => stepM A B p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  let X := ℕ × ℕ × MoveState × ℕ
  have hs : Computable fun p : X => p.2.2.1 := fst.comp (snd.comp snd)
  have hu := unpair.comp (fst.comp hs)
  let xs (p : X × ℕ) := (p.1.2.2.1.1.unpair.2,p.2.unpair.2) :: p.1.2.2.1.2
  have hx : Computable xs := list_cons.comp
    ((snd.comp (hu.comp fst)).pair (snd.comp (unpair.comp snd))) (snd.comp (hs.comp fst))
  have hm : Computable fun p : X × ℕ =>
      ((4,0,p.1.1,p.1.2.1,leftH (xs p)) : Machine) :=
    (Computable.const 4).pair ((Computable.const 0).pair ((fst.comp fst).pair
      ((fst.comp (snd.comp fst)).pair (leftH_pr.to_comp.comp hx))))
  have ho : Computable₂ fun (p : X × ℕ) i =>
      queryM A B (4,0,p.1.1,p.1.2.1,leftH (xs p)) (rightH (xs p)) i :=
    ((queryM_comp A B).comp ((hm.comp fst).pair
      ((rightH_pr.to_comp.comp (hx.comp fst)).pair snd))).to₂
  have ht : Computable fun p : X × ℕ => Nat.pair 0 p.1.2.2.2 :=
    Primrec₂.natPair.to_comp.comp (Computable.const 0) (snd.comp (snd.comp (snd.comp fst)))
  have hr := runO_comp (fst.comp (unpair.comp snd)) ho ht
  exact (Code.eval_part.comp ((Computable.ofNat Code).comp (fst.comp hu))
    (fst.comp snd)).bind (hr.map (snd.pair (hx.comp fst)).to₂).to₂

end Moves



open Nat.Partrec Denumerable

private theorem enumerateModels {L : Lang} (A : Model L) :
    ∃ F : ℕ → Model L, Function.Surjective F := by
  have HC (B : Model L) : ∃ c : Code, ∀ (r : ℕ) (xs : List ℕ),
      Code.eval c (Encodable.encode (r,xs)) = Part.some (Encodable.encode (B.rel r xs)) := by
    obtain ⟨c,hc⟩ := Code.exists_code.mp B.comp
    refine ⟨c, ?_⟩
    intro r xs
    rw [hc]
    simp [PFun.coe_val]
  choose c hc using HC
  have hinj : Function.Injective c := by
    intro B C he
    have hr : B.rel = C.rel := by
      funext r xs
      have h := hc B r xs
      rw [he, hc C r xs] at h
      exact Encodable.encode_injective (Part.some_injective h.symm)
    cases B
    cases C
    cases hr
    rfl
  let : Nonempty (Model L) := ⟨A⟩
  let : Countable (Model L) := hinj.countable
  exact exists_surjective_nat _

private theorem conIndex : ∃ e : ℕ, ∀ (o : ℕ → ℕ) (i : ℕ), 0 ∈ runO e o i := by
  have h : Computable (fun _ : ℕ => (0 : ℕ)) := Computable.const 0
  obtain ⟨c,hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp h.partrec)
  refine ⟨Nat.pair 0 (Encodable.encode c), ?_⟩
  intro o i
  rw [runO_plain, hc]
  exact ⟨trivial, rfl⟩

private def absurdF := ScottFrm.dis (some 0) (fun _ => ScottFrm.lit 0 [] false)

private theorem absurdF_closed (L : Lang) : Closed L 0 absurdF := by
  rw [absurdF, Closed]
  intro i hi
  exact (Nat.not_lt_zero i (hi 0 rfl)).elim

private theorem absurdF_no {L : Lang} (B : Model L) (e : ℕ) : ¬ RealizesF B absurdF [] e := by
  rw [absurdF, RealizesF]
  exact fun h => Nat.not_lt_zero _ (h.1 0 rfl)

private def twice (p : ScottFrm) := ScottFrm.imp (.imp p absurdF) absurdF

private theorem twice_iff {L : Lang} (B : Model L) (e : ℕ) (p : ScottFrm) :
    RealizesF B (twice p) [] e ↔ ∃ c, RealizesF B p [] c := by
  rw [twice, RealizesF]
  constructor
  · intro h
    by_contra ha
    obtain ⟨r,_,hr⟩ := h 0 (by
      rw [RealizesF]
      exact fun c hc => (ha ⟨c,hc⟩).elim)
    exact absurdF_no B r hr
  · rintro ⟨c,hc⟩ d hd
    rw [RealizesF] at hd
    obtain ⟨r,_,hr⟩ := hd c hc
    exact (absurdF_no B r hr).elim

theorem wrap {L : Lang} (A : Model L) (sep : ∀ B : Model L, ¬ Iso A B →
    ∃ p : ScottFrm, Closed L 0 p ∧ (∀ C : Model L, Iso A C → ∃ e, RealizesF C p [] e) ∧
      ¬ ∃ e, RealizesF B p [] e) :
    ∃ p : ScottFrm, Closed L 0 p ∧ ∀ B : Model L, (∃ e, RealizesF B p [] e) ↔ Iso A B := by
  obtain ⟨F, hF⟩ := enumerateModels A
  have h : ∀ i : ℕ, ∃ p : ScottFrm, Closed L 0 p ∧
      (∀ C : Model L, Iso A C → ∃ e, RealizesF C p [] e) ∧
      ((∃ e, RealizesF (F i) p [] e) → Iso A (F i)) := by
    intro i
    by_cases hiso : Iso A (F i)
    · refine ⟨.imp absurdF absurdF, ?_, ?_, fun _ => hiso⟩
      · rw [Closed]
        exact ⟨absurdF_closed L, absurdF_closed L⟩
      · intro C _
        refine ⟨0, ?_⟩
        rw [RealizesF]
        exact fun c hc => (absurdF_no C c hc).elim
    · obtain ⟨p,hp,hyes,hno⟩ := sep (F i) hiso
      exact ⟨p,hp,hyes,fun hx => (hno hx).elim⟩
  choose p hp hyes hno using h
  refine ⟨.con none (fun i => twice (p i)), ?_, ?_⟩
  · rw [Closed]
    intro i _
    rw [twice, Closed, Closed]
    exact ⟨⟨hp i, absurdF_closed L⟩, absurdF_closed L⟩
  · intro B
    constructor
    · rintro ⟨e,he⟩
      obtain ⟨i,rfl⟩ := hF B
      rw [RealizesF] at he
      obtain ⟨c,_,hc⟩ := he i (by simp [inside])
      exact hno i ((twice_iff _ _ _).mp hc)
    · intro hiso
      obtain ⟨e,he⟩ := conIndex
      refine ⟨e, ?_⟩
      rw [RealizesF]
      intro i _
      exact ⟨0, he _ i, (twice_iff _ _ _).mpr (hyes i B hiso)⟩



set_option maxHeartbeats 1000000 in
theorem root_neg {L : Lang} {A B : Model L} (h : ¬ Iso A B) :
    ¬ ∃ e, RealizesF B (rootF h) [] e := by
  rintro ⟨e,he⟩
  let P (k n : ℕ) (s : MoveState) (xs : List (ℕ × ℕ)) :=
    s.2 = xs ∧ xs.length = n ∧ n ≤ stopAt h k ∧
      RealizesF B (play h k n (leftH xs)) (rightH xs) s.1
  apply diagonal (checkD A B) (checkD_comp A B) (failsD h)
    (initM A B e) (stepM A B) outM (initM_pr A B e) (stepM_pr A B) outM_pr P
  · intro k
    rw [rootF, RealizesF] at he
    obtain ⟨a,ha,hr⟩ := he k (by simp [inside])
    refine ⟨(a,[]), ?_, rfl, rfl, Nat.zero_le _, hr⟩
    rw [initM, tracks_oracle (Tracks.root (h := h))]
    exact Part.mem_map _ ha
  · rintro k n ⟨c,ys⟩ xs ⟨rfl,hlen,hn,hr⟩
    change RealizesF B (play h k n (leftH ys)) (rightH ys) c at hr
    rw [play_eq h k n _ hn, RealizesF, RealizesF] at hr
    obtain ⟨z,hz,hz'⟩ := hr n
    rw [chooseF, RealizesF] at hz'
    let y := (c.unpair.2,z.unpair.2)
    have hb : RealizesF B (blockF h k n (leftH (y :: ys))) (rightH (y :: ys)) z.unpair.1 := by
      rw [leftH_cons, rightH_cons, hlen]
      exact hz'.2
    rw [blockF, RealizesF] at hb
    refine ⟨y, Part.mem_map _ hz, ?_, ?_⟩
    · obtain ⟨a,_,ha⟩ := hb (Nat.pair 1 0) (by simp [inside])
      simp only [columnF, Nat.unpair_pair, one_ne_zero, if_false] at ha
      exact (literal_real A B (y :: ys) (by simp) a).mp ha
    · intro t ht
      obtain ⟨a,ha,hr'⟩ := hb (Nat.pair 0 t) (by simp [inside])
      simp only [columnF, Nat.unpair_pair, ht, if_true] at hr'
      refine ⟨(a,y :: ys), ?_, rfl, by simp [hlen], earlier h hn ht, hr'⟩
      apply Part.mem_bind hz
      change (a,y :: ys) ∈ (runO z.unpair.1
        (queryM A B (4,0,k,n,leftH (y :: ys)) (rightH (y :: ys)))
        (Nat.pair 0 t)).map (fun b => (b,y :: ys))
      rw [tracks_oracle (Tracks.block (h := h) 0 k n _ hn)]
      exact Part.mem_map _ ha

theorem OMA.solution : type_of% @OMA.S_mo_451783.main := by
  intro L A
  apply wrap A
  intro B h
  refine ⟨rootF h, ?_, root_pos h, root_neg h⟩
  rw [rootF, Closed]
  intro k _
  exact play_closed h k 0 [] (Nat.zero_le _)

