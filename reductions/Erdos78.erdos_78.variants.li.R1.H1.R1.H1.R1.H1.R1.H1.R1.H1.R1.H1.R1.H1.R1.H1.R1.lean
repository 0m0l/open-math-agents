import OMAReductions.R_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-!
Reduces `Erdos78.erdos_78.variants.li.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1`
(an 8-register flat bit-memory RAM sumset disperser) to three clean layers:
- `H1`: existence of a polynomial-time two-source sumset disperser in a structured
  unlimited-register (`R + 1` registers) imperative RAM with read-only input,
- `H2`: every bounded-time `(R + 1)`-register structured program compiles to a
  structured 7-register RAM program (`maxOp = 9`, no separate input channel),
- `H3`: every structured 7-register RAM program compiles to a flat 8-register
  RAM instruction list `List (ℕ × ℕ × ℕ × ℕ)`.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

open Filter Finset
open List (replicate ofFn)

/-- Existence of a polynomial-time two-source sumset disperser in structured
`(R + 1)`-register imperative RAM. -/
def H1 : Prop :=
  ∃ D K R : ℕ, let N := R + 1
  let M := ℕ → ℕ → List Bool → List ℕ → List Bool → Option (ℕ × List ℕ × List Bool)
  let p0 : M := fun _ f _ rs m => some (f,rs,m)
  let pA (o d a b : ℕ) : M := fun c f i rs m =>
    match f with
    | 0 => none
    | k+1 =>
      let x := rs.getD (a%N) 0; let y := rs.getD (b%N) 0; let w v := some (k, rs.set (d%N) (min v c), m)
      match o with
      | 0 => w a | 1 => w (x+y) | 2 => w (x-y) | 3 => w (x*y) | 4 => w (x/y)
      | 5 => w (x%y) | 6 => w (if x≤y then 1 else 0) | 7 => w (if m.getD x false then 1 else 0)
      | 8 => some (k, rs, m.set (rs.getD (d%N) 0) (x≠0)) | _ => w (if i.getD x false then 1 else 0)
  let pS (g1 g2 : M) : M := fun c f i rs m => (g1 c f i rs m).bind fun (k,r1,m1) => g2 c k i r1 m1
  let pI (q : ℕ) (g1 g2 : M) : M := fun c f i rs m =>
    match f with
    | 0 => none
    | k+1 =>
      if rs.getD (q%N) 0 = 0 then g1 c k i rs m
      else match g2 c k i rs m with | some (k'+1,r2,m2) => some (k',r2,m2) | _ => none
  let pW (q : ℕ) (gb : M) : M := fun c f i rs m =>
    ((List.range (f+1)).foldl (fun st _ => match st with
      | some (false,k+1,rs,m) => if rs.getD (q%N) 0 = 0 then some (true,k,rs,m)
        else match gb c k i rs m with | some (k'+1,r',m') => some (false,k',r',m') | _ => none
      | _ => st) (some (false,f,rs,m))).bind fun (dn,k,rs,m) => if dn then some (k,rs,m) else none
  let InM (F : M) : Prop := ∀ P : M → Prop, P p0 → (∀ o d a b, o < 10 → P (pA o d a b)) →
    (∀ g1 g2, P g1 → P g2 → P (pS g1 g2)) → (∀ q g1 g2, P g1 → P g2 → P (pI q g1 g2)) →
    (∀ q gb, P gb → P (pW q gb)) → P F
  ∃ F : M, InM F ∧ ∀ᶠ w : ℕ in atTop, ∀ A B : Finset (Fin w → Bool),
    w^D ≤ A.card → w^D ≤ B.card → ∀ c : Bool, ∃ x ∈ A, ∃ y ∈ B, ∃ rem r' m',
      F (w^K+w) (w^K+w) (ofFn (fun j => xor (x j) (y j))) (w :: replicate R 0) (replicate (w^K+w) false) = some (rem,r',m') ∧
      decide (r'.getD 0 0 ≠ 0) = c

/-- Every bounded-time `(R + 1)`-register structured program compiles to a
structured 7-register RAM program (`maxOp = 9`). -/
def H2 : Prop :=
  ∀ K R : ℕ, let M := ℕ → ℕ → List Bool → List ℕ → List Bool → Option (ℕ × List ℕ × List Bool)
  let InP (n mo : ℕ) (F : M) : Prop :=
    let p0 : M := fun _ f _ r m => some (f,r,m)
    let pA o d a b : M := fun c f i r m =>
      match f with
      | 0 => none
      | k+1 =>
        let x := r.getD (a%n) 0; let y := r.getD (b%n) 0; let w v := some (k, r.set (d%n) (min v c), m)
        match o with
        | 0 => w a | 1 => w (x+y) | 2 => w (x-y) | 3 => w (x*y) | 4 => w (x/y)
        | 5 => w (x%y) | 6 => w (if x≤y then 1 else 0) | 7 => w (if m.getD x false then 1 else 0)
        | 8 => some (k, r, m.set (r.getD (d%n) 0) (x≠0)) | _ => w (if i.getD x false then 1 else 0)
    let pS g1 g2 : M := fun c f i r m => (g1 c f i r m).bind fun (k,r1,m1) => g2 c k i r1 m1
    let pI q g1 g2 : M := fun c f i r m =>
      match f with
      | 0 => none
      | k+1 =>
        if r.getD (q%n) 0 = 0 then g1 c k i r m else match g2 c k i r m with | some (k'+1,r2,m2) => some (k',r2,m2) | _ => none
    let pW q gb : M := fun c f i r m =>
      ((List.range (f+1)).foldl (fun st _ => match st with
        | some (false,k+1,r,m) => if r.getD (q%n) 0 = 0 then some (true,k,r,m)
          else match gb c k i r m with | some (k'+1,r',m') => some (false,k',r',m') | _ => none
        | _ => st) (some (false,f,r,m))).bind fun (dn,k,r,m) => if dn then some (k,r,m) else none
    ∀ P : M → Prop, P p0 → (∀ o d a b, o < mo → P (pA o d a b)) →
      (∀ g1 g2, P g1 → P g2 → P (pS g1 g2)) → (∀ q g1 g2, P g1 → P g2 → P (pI q g1 g2)) →
      (∀ q gb, P gb → P (pW q gb)) → P F
  ∀ F : M, InP (R+1) 10 F → ∃ K' : ℕ, ∃ G : M, InP 7 9 G ∧
    ∀ᶠ w : ℕ in atTop, ∀ i : List Bool, i.length = w → ∀ rem r' m',
      F (w^K+w) (w^K+w) i (w :: replicate R 0) (replicate (w^K+w) false) = some (rem,r',m') →
      ∃ remS rS mS, G (w^K'+w) (w^K'+w) [] (w :: replicate 7 0) (i ++ replicate (w^K'+w) false) = some (remS,rS,mS) ∧
        mS.headD false = decide (r'.getD 0 0 ≠ 0)

/-- Every structured 7-register RAM program compiles to a flat 8-register RAM program. -/
def H3 : Prop :=
  ∀ K : ℕ, let M := ℕ → ℕ → List Bool → List ℕ → List Bool → Option (ℕ × List ℕ × List Bool)
  let op n c o d a b (r : List ℕ) (m : List Bool) :=
    let x := r.getD (a%n) 0; let y := r.getD (b%n) 0; let w v := (r.set (d%n) (min v c), m)
    match o with
    | 0 => w a | 1 => w (x+y) | 2 => w (x-y) | 3 => w (x*y) | 4 => w (x/y)
    | 5 => w (x%y) | 6 => w (if x≤y then 1 else 0) | 7 => w (if m.getD x false then 1 else 0)
    | _ => (r, m.set (r.getD (d%n) 0) (x≠0))
  let p0 : M := fun _ f _ r m => some (f,r,m)
  let pA o d a b : M := fun c f _ r m => match f with | 0 => none | k+1 => let z := op 7 c o d a b r m; some (k,z.1,z.2)
  let pS g1 g2 : M := fun c f i r m => (g1 c f i r m).bind fun (k,r1,m1) => g2 c k i r1 m1
  let pI q g1 g2 : M := fun c f i r m =>
    match f with
    | 0 => none
    | k+1 =>
      if r.getD (q%7) 0 = 0 then g1 c k i r m else match g2 c k i r m with | some (k'+1,r2,m2) => some (k',r2,m2) | _ => none
  let pW q gb : M := fun c f i r m =>
    ((List.range (f+1)).foldl (fun st _ => match st with
      | some (false,k+1,r,m) => if r.getD (q%7) 0 = 0 then some (true,k,r,m)
        else match gb c k i r m with | some (k'+1,r',m') => some (false,k',r',m') | _ => none
      | _ => st) (some (false,f,r,m))).bind fun (dn,k,r,m) => if dn then some (k,r,m) else none
  let InS G := ∀ P : M → Prop, P p0 → (∀ o d a b, o < 9 → P (pA o d a b)) →
    (∀ g1 g2, P g1 → P g2 → P (pS g1 g2)) → (∀ q g1 g2, P g1 → P g2 → P (pI q g1 g2)) → (∀ q gb, P gb → P (pW q gb)) → P G
  ∀ G, InS G → ∃ p : List (ℕ × ℕ × ℕ × ℕ), ∀ w i remS rS mS, let c := w^K+w; let rs := w :: replicate 7 0; let ms := i ++ replicate c false
    G c c [] rs ms = some (remS,rS,mS) →
    ((List.range c).foldl (fun s _ =>
      match p[s.1]? with
      | none => s
      | some (o,d,a,b) =>
        if o < 9 then let z := op 8 c o d a b s.2.1 s.2.2; (s.1+1,z.1,z.2)
        else (if s.2.1.getD (a%8) 0 = 0 then min b p.length else s.1+1,s.2.1,s.2.2)) (0,rs,ms)).2.2.headD false = mS.headD false

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨D, K, R, F, hF, hdisp⟩ hcompM hcompS
  obtain ⟨K', G, hG, hQ⟩ := hcompM K R F hF
  obtain ⟨p, hp⟩ := hcompS K' G fun P a0 aA aS aI aW =>
    hG P a0 (fun o d a b ho => by
      convert aA o d a b ho using 1
      funext c f i r m
      cases f with
      | zero => rfl
      | succ k => rcases o with _ | _ | _ | _ | _ | _ | _ | _ | _ | o <;> first | rfl | omega) aS aI aW
  refine ⟨D, K', p, ?_⟩
  filter_upwards [hdisp, hQ] with w hwdisp hwQ
  intro A B hAc hBc c
  obtain ⟨x, hx, y, hy, rem, regs', mem', hevalM, hout⟩ := hwdisp A B hAc hBc c
  let z : List Bool := List.ofFn (fun j : Fin w => xor (x j) (y j))
  have hzlen : z.length = w := by simp [z]
  obtain ⟨remS, regsS, memS, hevalS, hmemS⟩ := hwQ z hzlen rem regs' mem' hevalM
  have hram := hp w z remS regsS memS hevalS
  refine ⟨x, hx, y, hy, ?_⟩
  dsimp only at hram ⊢
  rw [← hout, ← hmemS, ← hram]
  refine congrArg (fun st : ℕ × List ℕ × List Bool => st.2.2.headD false) ?_
  let f1 : (ℕ × List ℕ × List Bool) → ℕ → (ℕ × List ℕ × List Bool) := fun s _ =>
    match p[s.1]? with
    | none => s
    | some (o, d, a, b) =>
      let ra := s.2.1.getD (a % 8) 0
      let rb := s.2.1.getD (b % 8) 0
      let wr v := (s.1 + 1, s.2.1.set (d % 8) (min v (w ^ K' + w)), s.2.2)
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
      | _ => (if ra = 0 then min b p.length else s.1 + 1, s.2.1, s.2.2)
  let f2 : (ℕ × List ℕ × List Bool) → ℕ → (ℕ × List ℕ × List Bool) := fun s _ =>
    match p[s.1]? with
    | none => s
    | some (o, d, a, b) =>
      if o < 9 then
        let z :=
          (let x := s.2.1.getD (a % 8) 0
           let y := s.2.1.getD (b % 8) 0
           let wr v := (s.2.1.set (d % 8) (min v (w ^ K' + w)), s.2.2)
           match o with
           | 0 => wr a
           | 1 => wr (x + y)
           | 2 => wr (x - y)
           | 3 => wr (x * y)
           | 4 => wr (x / y)
           | 5 => wr (x % y)
           | 6 => wr (if x ≤ y then 1 else 0)
           | 7 => wr (if s.2.2.getD x false then 1 else 0)
           | _ => (s.2.1, s.2.2.set (s.2.1.getD (d % 8) 0) (x ≠ 0)))
        (s.1 + 1, z.1, z.2)
      else (if s.2.1.getD (a % 8) 0 = 0 then min b p.length else s.1 + 1, s.2.1, s.2.2)
  have hstep : ∀ (s : ℕ × List ℕ × List Bool) (n : ℕ), f1 s n = f2 s n := by
    intro s n
    dsimp only [f1, f2]
    cases p[s.1]? with
    | none => rfl
    | some q =>
      rcases q with ⟨o, d, a, b⟩
      rcases o with _ | _ | _ | _ | _ | _ | _ | _ | _ | o <;> simp
  have hfold : ∀ (l : List ℕ) (s : ℕ × List ℕ × List Bool), l.foldl f1 s = l.foldl f2 s := by
    intro l
    induction l with
    | nil => intro s; rfl
    | cons a t ih =>
      intro s
      simp only [List.foldl_cons, hstep s a]
      exact ih _
  exact hfold _ _

end OMA.R_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
