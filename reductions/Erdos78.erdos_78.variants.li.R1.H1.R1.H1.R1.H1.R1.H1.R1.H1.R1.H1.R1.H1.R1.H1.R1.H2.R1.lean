import OMAReductions.R_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-!
Splits the structured-RAM compiler leaf
Erdos78.erdos_78.variants.li.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2
into two independent compiler passes:
- H1 (input elimination): every (R+1)-register program with a read-only input
  channel (maxOp 10) compiles to an (R'+1)-register program without input
  channel (maxOp 9) that finds the input at the front of memory; the
  nonzero-ness of register 0 at the end is kept.
- H2 (register packing): every (R+1)-register program without input channel
  (maxOp 9) compiles to a 7-register program (maxOp 9) that writes the
  nonzero-ness of register 0 into memory cell 0.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

open Filter
open List (replicate)

/-- Input elimination: move the read-only input channel into memory. -/
def H1 : Prop :=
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
  ∀ F : M, InP (R+1) 10 F → ∃ K' R' : ℕ, ∃ G : M, InP (R'+1) 9 G ∧
    ∀ᶠ w : ℕ in atTop, ∀ i : List Bool, i.length = w → ∀ rem r' m',
      F (w^K+w) (w^K+w) i (w :: replicate R 0) (replicate (w^K+w) false) = some (rem,r',m') →
      ∃ rem2 r2 m2, G (w^K'+w) (w^K'+w) [] (w :: replicate R' 0) (i ++ replicate (w^K'+w) false) = some (rem2,r2,m2) ∧
        decide (r2.getD 0 0 ≠ 0) = decide (r'.getD 0 0 ≠ 0)

/-- Register packing: compile (R+1) registers down to 7 and write the output bit to memory. -/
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
  ∀ G : M, InP (R+1) 9 G → ∃ K' : ℕ, ∃ G' : M, InP 7 9 G' ∧
    ∀ᶠ w : ℕ in atTop, ∀ i : List Bool, i.length = w → ∀ rem r' m',
      G (w^K+w) (w^K+w) [] (w :: replicate R 0) (i ++ replicate (w^K+w) false) = some (rem,r',m') →
      ∃ remS rS mS, G' (w^K'+w) (w^K'+w) [] (w :: replicate 7 0) (i ++ replicate (w^K'+w) false) = some (remS,rS,mS) ∧
        mS.headD false = decide (r'.getD 0 0 ≠ 0)

theorem main : H1 → H2 → OMA.R_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 K R M InP F hF
  obtain ⟨K1, R1, G, hG, hQ⟩ := h1 K R F hF
  obtain ⟨K2, G', hG', hQ'⟩ := h2 K1 R1 G hG
  refine ⟨K2, G', hG', ?_⟩
  filter_upwards [hQ, hQ'] with w hw hw'
  intro i hi rem r' m' hF'
  obtain ⟨rem2, r2, m2, hG2, hd⟩ := hw i hi rem r' m' hF'
  obtain ⟨remS, rS, mS, hS, hout⟩ := hw' i hi rem2 r2 m2 hG2
  exact ⟨remS, rS, mS, hS, hout.trans hd⟩

end OMA.R_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
