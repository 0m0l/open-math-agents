import OMAReductions.R_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-!
Reduces `Erdos78.erdos_78.variants.li.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1`
(a sumset disperser in the rich bitvector algebra) to:
- `H1`: existence of a bounded-time 8-register bit-memory RAM program computing
  a two-source sumset disperser on `Fin w -> Bool` (free of `RichAlg` and `List Bool`
  encoding boilerplate), and
- `H2`: every bounded-time 8-register bit-memory RAM program compiles into the
  rich bitvector algebra.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

open Filter Finset BitstringEncoding
open List (replicate zipWith foldr foldl tail reverse take drop headD)

private lemma toFn_injOn (w : ℕ) :
    Set.InjOn (fun (u : List Bool) (j : Fin w) => u.getD j.val false) {u : List Bool | u.length = w} := by
  intro u hu v hv h
  apply List.ext_getElem (hu.trans hv.symm)
  intro i hi _
  have hiu : i < w := hu ▸ hi
  have hij := congrFun h ⟨i, hiu⟩
  simpa [List.getD, hi, hu ▸ hi, hv ▸ hiu] using hij

private lemma ofFn_xor_eq_zipWith {w : ℕ} (u v : List Bool) (hu : u.length = w) (hv : v.length = w) :
    List.ofFn (fun j : Fin w => xor (u.getD j.val false) (v.getD j.val false)) = zipWith xor u v := by
  apply List.ext_getElem
  · simp [hu, hv]
  · intro i hi₁ hi₂
    have hiw : i < w := by simpa using hi₁
    have hiu : i < u.length := hu.symm ▸ hiw
    have hiv : i < v.length := hv.symm ▸ hiw
    simp [List.getD, hiu, hiv]

/-- Existence of a polynomial-time 8-register bit-memory RAM program computing
a two-source sumset disperser on `Fin w → Bool`. -/
def H1 : Prop :=
  ∃ D K : ℕ, ∃ p : List (ℕ × ℕ × ℕ × ℕ),
    ∀ᶠ w : ℕ in atTop, ∀ A B : Finset (Fin w → Bool),
      w ^ D ≤ A.card → w ^ D ≤ B.card →
      ∀ c : Bool, ∃ x ∈ A, ∃ y ∈ B,
        (let cap := w ^ K + w
         ((List.range cap).foldl (fun s _ =>
           match p[s.1]? with
           | none => s
           | some (o, d, a, b) =>
             let ra := s.2.1.getD (a % 8) 0
             let rb := s.2.1.getD (b % 8) 0
             let wr v := (s.1 + 1, s.2.1.set (d % 8) (min v cap), s.2.2)
             match o with
             | 0 => wr a
             | 1 => wr (ra + rb)
             | 2 => wr (ra - rb)
             | 3 => wr (ra * rb)
             | 4 => wr (ra / rb)
             | 5 => wr (ra % rb)
             | 6 => wr (if ra ≤ rb then 1 else 0)
             | 7 => wr (if s.2.2.getD ra false then 1 else 0)
             | 8 => (s.1 + 1, s.2.1, s.2.2.set (s.2.1.getD (d % 8) 0) (ra ≠ 0))
             | _ => (if ra = 0 then min b p.length else s.1 + 1, s.2.1, s.2.2))
           (0, w :: replicate 7 0, List.ofFn (fun j => xor (x j) (y j)) ++ replicate cap false)).2.2.headD false) = c

/-- Every polynomial-time 8-register bit-memory RAM program belongs to the
rich bitvector algebra. -/
def H2 : Prop :=
  ∀ (K : ℕ) (p : List (ℕ × ℕ × ℕ × ℕ)), let F := List Bool → List Bool
  ∀ P : F → Prop, let L (f : F) x := (f x).length; let U n := replicate n false
  let h x := headD x false; let A o := ∀ f g, P f → P g → P fun x => U (o (L f x) (L g x))
  let B (k : F → F → F) := ∀ f g, P f → P g → P (k f g)
  P id → (∀ l, P fun _ => l) → P delimit →
  P (fun x => (undelimit x).elim [] Prod.fst) → P (fun x => (undelimit x).elim [] Prod.snd) →
  B (fun f b x => take (L b x) (f x)) → B (fun f b x => drop (L b x) (f x)) →
  (∀ c t e, P c → P t → P e → P fun x => if h (c x) then t x else e x) →
  (∀ b c, P b → P fun x => replicate (L b x) c) →
  B (fun f g x => zipWith xor (f x) (g x)) → B (fun f g x => zipWith and (f x) (g x)) →
  B (fun f g x => [decide (L f x ≤ L g x)]) → A (· * ·) → A (· / ·) → A (· % ·) →
  (∀ v i b, P v → P i → P b → P fun x => (v x).set (L i x) (h (b x))) →
  (∀ n b s d, P n → P b → P s → P d → P fun x => (List.range (L n x)).foldl (fun a i => take (L d x) (s (delimit (U i) ++ delimit a ++ x))) (take (L d x) (b x))) →
  (∀ f, P f → P fun x => Nat.bits (L f x)) →
  (∀ b d, P b → P d → P fun x => U (min (foldr (fun t a => 2 * a + if t then 1 else 0) 0 (b x)) (L d x))) →
  (∀ g f, P g → P f → P fun x => g (f x)) → B (fun f g x => f x ++ g x) →
  P fun x => let c := x.length ^ K + x.length; [((List.range c).foldl (fun s _ =>
    match p[s.1]? with
    | none => s
    | some (o, d, a, b) =>
      let ra := s.2.1.getD (a % 8) 0; let rb := s.2.1.getD (b % 8) 0; let w v := (s.1 + 1, s.2.1.set (d % 8) (min v c), s.2.2)
      match o with
      | 0 => w a | 1 => w (ra + rb) | 2 => w (ra - rb) | 3 => w (ra * rb) | 4 => w (ra / rb) | 5 => w (ra % rb)
      | 6 => w (if ra ≤ rb then 1 else 0) | 7 => w (if s.2.2.getD ra false then 1 else 0)
      | 8 => (s.1 + 1, s.2.1, s.2.2.set (s.2.1.getD (d % 8) 0) (ra ≠ 0))
      | _ => (if ra = 0 then min b p.length else s.1 + 1, s.2.1, s.2.2)) (0, x.length :: replicate 7 0, x ++ U c)).2.2.headD false]

theorem main : H1 → H2 → OMA.R_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨D, K, p, hdisp⟩ hcomp
  let G : List Bool → List Bool := fun x =>
    let c := x.length ^ K + x.length
    [((List.range c).foldl (fun s _ =>
      match p[s.1]? with
      | none => s
      | some (o, d, a, b) =>
        let ra := s.2.1.getD (a % 8) 0
        let rb := s.2.1.getD (b % 8) 0
        let w v := (s.1 + 1, s.2.1.set (d % 8) (min v c), s.2.2)
        match o with
        | 0 => w a
        | 1 => w (ra + rb)
        | 2 => w (ra - rb)
        | 3 => w (ra * rb)
        | 4 => w (ra / rb)
        | 5 => w (ra % rb)
        | 6 => w (if ra ≤ rb then 1 else 0)
        | 7 => w (if s.2.2.getD ra false then 1 else 0)
        | 8 => (s.1 + 1, s.2.1, s.2.2.set (s.2.1.getD (d % 8) 0) (ra ≠ 0))
        | _ => (if ra = 0 then min b p.length else s.1 + 1, s.2.1, s.2.2))
      (0, x.length :: replicate 7 0, x ++ replicate c false)).2.2.headD false]
  refine ⟨D, G, ?_, ?_⟩
  · intro P h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
    exact hcomp K p P h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
  · filter_upwards [hdisp] with w hw
    intro A B hA hB hAc hBc c
    let toFn (u : List Bool) (j : Fin w) : Bool := u.getD j.val false
    let A' := A.image toFn
    let B' := B.image toFn
    have hA'c : w ^ D ≤ A'.card := by
      rw [card_image_of_injOn (fun a ha b hb => toFn_injOn w (hA a ha) (hA b hb))]
      exact hAc
    have hB'c : w ^ D ≤ B'.card := by
      rw [card_image_of_injOn (fun a ha b hb => toFn_injOn w (hB a ha) (hB b hb))]
      exact hBc
    obtain ⟨x', hx', y', hy', hxy⟩ := hw A' B' hA'c hB'c c
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx'
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hy'
    refine ⟨u, hu, v, hv, ?_⟩
    have hlen : (zipWith xor u v).length = w := by simp [hA u hu, hB v hv]
    have hvec : List.ofFn (fun j : Fin w => xor (toFn u j) (toFn v j)) = zipWith xor u v :=
      ofFn_xor_eq_zipWith u v (hA u hu) (hB v hv)
    simpa [G, hlen, hvec] using hxy

end OMA.R_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
