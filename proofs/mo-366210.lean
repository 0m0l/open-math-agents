import OMAStatements.S_mo_366210

open OMA.S_mo_366210
open Nat.Partrec.Code Computable

namespace OMA.P_mo_366210

def Approx (f : ℕ → ℕ) := ∃ F : ℕ × ℕ → ℕ, Computable F ∧
    ∀ x, ∃ a, ∀ b ≥ a, F (x,b) = f x

theorem oracleApprox (S : ℕ → Prop) (c : ℕ → ℕ) (hs : REPred S)
    (hc : ∀ n, (c n = 1 ↔ S n) ∧ (c n = 0 ↔ ¬ S n)) : Approx c := by
  classical
  have hp : Partrec (fun n => (Part.assert (S n) (fun _ => Part.some ())) |>.map (fun _ => (0 : ℕ))) :=
    hs.map ((const 0).to₂)
  obtain ⟨d, hd⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hp)
  have hdom (n : ℕ) : (eval d n).Dom ↔ S n := by rw [hd]; change (Part.assert (S n) (fun _ => Part.some ())).Dom ↔ S n; exact ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩
  let E : ℕ × ℕ → Option ℕ := fun p => evaln p.2 d p.1
  have hE : Computable E := primrec_evaln.to_comp.comp ((snd.pair (const d)).pair fst)
  refine ⟨fun p => (E p).casesOn 0 (fun _ => 1),
    option_casesOn (f := fun _ => 0) (g := fun _ _ => 1) hE (const 0) ((const 1).to₂), ?_⟩
  intro x
  by_cases h : S x
  · have hmem : ∃ v, v ∈ eval d x := Part.dom_iff_mem.mp ((hdom x).mpr h)
    obtain ⟨v, hv⟩ := hmem
    obtain ⟨k, hk⟩ := evaln_complete.mp hv
    refine ⟨k, fun b hb => ?_⟩
    have he := evaln_mono hb hk
    change v ∈ E (x,b) at he
    rw [Option.mem_def] at he
    simp [he, (hc x).1.mpr h]
  · refine ⟨0, fun b _ => ?_⟩
    have he : E (x,b) = none := by
      cases hh : E (x,b) with
      | none => rfl
      | some v =>
        exfalso
        apply h
        apply (hdom x).mp
        apply Part.dom_iff_mem.mpr
        exact ⟨v, evaln_sound (show v ∈ evaln b d x from hh)⟩
    simp [he, (hc x).2.mpr h]

set_option maxHeartbeats 2000000 in
theorem approx_prs {c f : ℕ → ℕ} (hc : Approx c) (hf : PRS c f) : Approx f := by
  induction hf with
  | zero => exact ⟨fun _ => 0, const 0, fun _ => ⟨0, fun _ _ => rfl⟩⟩
  | succ => exact ⟨fun p => p.1.succ, succ.comp fst, fun _ => ⟨0, fun _ _ => rfl⟩⟩
  | left => exact ⟨fun p => p.1.unpair.1, fst.comp (Computable.unpair.comp fst), fun _ => ⟨0, fun _ _ => rfl⟩⟩
  | right => exact ⟨fun p => p.1.unpair.2, snd.comp (Computable.unpair.comp fst), fun _ => ⟨0, fun _ _ => rfl⟩⟩
  | oracle => exact hc
  | @pair f g _ _ ihf ihg =>
    obtain ⟨F, hF, hf⟩ := ihf
    obtain ⟨G, hG, hg⟩ := ihg
    refine ⟨fun p => Nat.pair (F p) (G p), Primrec₂.natPair.to_comp.comp hF hG, ?_⟩
    intro x
    obtain ⟨a, ha⟩ := hf x
    obtain ⟨d, hd⟩ := hg x
    exact ⟨max a d, fun b hb => by dsimp; rw [ha b (by omega), hd b (by omega)]⟩
  | @comp f g _ _ ihf ihg =>
    obtain ⟨F, hF, hf⟩ := ihf
    obtain ⟨G, hG, hg⟩ := ihg
    refine ⟨fun p => F (G p,p.2), hF.comp (hG.pair snd), ?_⟩
    intro x
    obtain ⟨a, ha⟩ := hf (g x)
    obtain ⟨d, hd⟩ := hg x
    exact ⟨max a d, fun b hb => by dsimp; rw [hd b (by omega), ha b (by omega)]⟩
  | @prec f g _ _ ihf ihg =>
    obtain ⟨F, hF, hf⟩ := ihf
    obtain ⟨G, hG, hg⟩ := ihg
    let H : ℕ × ℕ → ℕ := fun p => p.1.unpair.2.rec (F (p.1.unpair.1,p.2))
      (fun y i => G (Nat.pair p.1.unpair.1 (Nat.pair y i),p.2))
    have hleft : Computable (fun p : ℕ × ℕ => p.1.unpair.1) := fst.comp (Computable.unpair.comp fst)
    have hright : Computable (fun p : ℕ × ℕ => p.1.unpair.2) := snd.comp (Computable.unpair.comp fst)
    have hstep : Computable (fun p : (ℕ × ℕ) × (ℕ × ℕ) =>
        G (Nat.pair p.1.1.unpair.1 (Nat.pair p.2.1 p.2.2),p.1.2)) :=
      hG.comp ((Primrec₂.natPair.to_comp.comp (hleft.comp fst)
        (Primrec₂.natPair.to_comp.comp (fst.comp snd) (snd.comp snd))).pair (snd.comp fst))
    refine ⟨H, Computable.nat_rec hright (hF.comp (hleft.pair snd)) hstep.to₂, ?_⟩
    intro x
    change ∃ a, ∀ b ≥ a, (Nat.rec (motive := fun _ => ℕ) (F (x.unpair.1,b))
      (fun y i => G (Nat.pair x.unpair.1 (Nat.pair y i),b)) x.unpair.2) =
      Nat.rec (motive := fun _ => ℕ) (f x.unpair.1) (fun y i => g (Nat.pair x.unpair.1 (Nat.pair y i))) x.unpair.2
    generalize x.unpair.1 = z
    generalize x.unpair.2 = n
    induction n with
    | zero => exact hf z
    | succ n ih =>
      obtain ⟨a, ha⟩ := ih
      obtain ⟨d, hd⟩ := hg (Nat.pair z (Nat.pair n (n.rec (f z)
        (fun y i => g (Nat.pair z (Nat.pair y i))))))
      refine ⟨max a d, fun b hb => ?_⟩
      change G (Nat.pair z (Nat.pair n (n.rec (F (z,b))
        (fun y i => G (Nat.pair z (Nat.pair y i),b)))),b) =
        g (Nat.pair z (Nat.pair n (n.rec (f z) (fun y i => g (Nat.pair z (Nat.pair y i))))))
      rw [ha b (by omega), hd b (by omega)]

end OMA.P_mo_366210

open OMA.P_mo_366210

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_366210.main := by
  classical
  constructor
  · intro S c hs hc f hf
    obtain ⟨F, hF, hlim⟩ := approx_prs (oracleApprox S c hs hc) hf
    refine ⟨fun x z a b => F (x,a+b) = z, ?_, ?_⟩
    · have hA : Computable (fun p : ℕ × ℕ × ℕ × ℕ => F (p.1,p.2.2.1+p.2.2.2)) :=
        hF.comp (fst.pair (Primrec.nat_add.to_comp.comp (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd))))
      exact ((Primrec.eq.decide.to_comp.comp hA (fst.comp snd)).computablePred)
    · intro x z
      obtain ⟨k, hk⟩ := hlim x
      constructor
      · rintro rfl
        exact ⟨k, fun b => hk (k+b) (by omega)⟩
      · rintro ⟨a, ha⟩
        exact (hk (a+k) (by omega)).symm.trans (ha k)
  · let S : ℕ → Prop := fun n => (eval (Denumerable.ofNat Nat.Partrec.Code n) 0).Dom
    let c : ℕ → ℕ := fun n => if S n then 1 else 0
    have hs : REPred S := (eval_part.comp (Computable.ofNat _) (const 0)).dom_re
    refine ⟨S,c,hs,fun n => by by_cases h : S n <;> simp [c,h],c,PRS.oracle,?_⟩
    rintro ⟨R,hR,hgraph⟩
    obtain ⟨B,hB,hBeq⟩ := ComputablePred.computable_iff.mp hR
    have hh : Computable₂ (fun (d : Nat.Partrec.Code) (a : ℕ) => B (Encodable.encode d,0,a)) :=
      (hB.comp ((Computable.encode.comp fst).pair ((const 0).pair snd))).to₂
    have hr : Partrec (fun d => Nat.rfind fun a => Part.some (B (Encodable.encode d,0,a))) :=
      Partrec.rfind hh.partrec₂
    apply ComputablePred.halting_problem_not_re 0
    refine hr.dom_re.of_eq fun d => ?_
    refine (Nat.rfind_dom (p := fun a => Part.some (B (Encodable.encode d,0,a)))).trans ?_
    have he : (∃ a, B (Encodable.encode d,0,a) = true) ↔ c (Encodable.encode d) = 0 := by
      rw [hgraph]
      constructor
      · rintro ⟨a, ha⟩
        exact ⟨a, (congrFun hBeq (Encodable.encode d,0,a)).mpr ha⟩
      · rintro ⟨a, ha⟩
        exact ⟨a, (congrFun hBeq (Encodable.encode d,0,a)).mp ha⟩
    simp only [Part.mem_some_iff, Part.some_dom, implies_true, and_true]
    simp only [eq_comm (a := true)]
    rw [he]
    simp [c,S,Denumerable.ofNat_encode]
