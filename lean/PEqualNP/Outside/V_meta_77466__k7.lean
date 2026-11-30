import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_77466__k7
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn0 (x : Fin 6 → Bool) : Bool := (18369895542418373280 : ℕ).testBit (tableIndex x)
def fn1 (x : Fin 5 → Bool) : Bool := (3938511040 : ℕ).testBit (tableIndex x)
def fn2 (x : Fin 4 → Bool) : Bool := (63720 : ℕ).testBit (tableIndex x)

def rowVec (n r : Nat) : Fin n → Bool :=
  fun j => r.testBit j.val

def insertBit {n : Nat} (i : Fin (n + 1)) (b : Bool) (x : Fin n → Bool) : Fin (n + 1) → Bool :=
  fun j =>
    if h1 : j.val < i.val then x ⟨j.val, by omega⟩
    else if h2 : j.val = i.val then b
    else x ⟨j.val - 1, by omega⟩

inductive SVal where
  | c (b : Bool)
  | w (idx : Nat)

def SVal.eval (ws : List Bool) : SVal → Bool
  | SVal.c b => b
  | SVal.w idx => ws.getD idx false

def svGet (mp : List SVal) (k : Nat) : SVal :=
  mp.getD k (SVal.c false)

def initMap (n : Nat) (i : Fin (n + 1)) (b : Bool) : List SVal :=
  List.ofFn fun j : Fin (n + 1) =>
    if j.val < i.val then SVal.w j.val
    else if j.val = i.val then SVal.c b
    else SVal.w (j.val - 1)

def stepAnd2 (a1 a2 : SVal) (nextW : Nat) : SVal × Option Gate :=
  match a1, a2 with
  | SVal.c false, _ => (SVal.c false, none)
  | _, SVal.c false => (SVal.c false, none)
  | SVal.c true, v => (v, none)
  | v, SVal.c true => (v, none)
  | SVal.w i1, SVal.w i2 => (SVal.w nextW, some ⟨GateOp.and, [i1, i2]⟩)

def stepOr2 (a1 a2 : SVal) (nextW : Nat) : SVal × Option Gate :=
  match a1, a2 with
  | SVal.c true, _ => (SVal.c true, none)
  | _, SVal.c true => (SVal.c true, none)
  | SVal.c false, v => (v, none)
  | v, SVal.c false => (v, none)
  | SVal.w i1, SVal.w i2 => (SVal.w nextW, some ⟨GateOp.or, [i1, i2]⟩)

def stepNot1 (a1 : SVal) (nextW : Nat) : SVal × Option Gate :=
  match a1 with
  | SVal.c v => (SVal.c (!v), none)
  | SVal.w i1 => (SVal.w nextW, some ⟨GateOp.not, [i1]⟩)

def stepGate (g : Gate) (mp : List SVal) (nextW : Nat) : SVal × Option Gate :=
  match g.op, g.inputs with
  | GateOp.and, [] => (SVal.c true, none)
  | GateOp.and, [k1] => (svGet mp k1, none)
  | GateOp.and, [k1, k2] => stepAnd2 (svGet mp k1) (svGet mp k2) nextW
  | GateOp.or, [] => (SVal.c false, none)
  | GateOp.or, [k1] => (svGet mp k1, none)
  | GateOp.or, [k1, k2] => stepOr2 (svGet mp k1) (svGet mp k2) nextW
  | GateOp.not, [] => (SVal.c true, none)
  | GateOp.not, k1 :: _ => stepNot1 (svGet mp k1) nextW
  | _, _ => (SVal.c false, none)

def reduceGates : Nat → List Gate → List SVal → List SVal × List Gate
  | _, [], mp => (mp, [])
  | nextW, g :: gs, mp =>
    let res := stepGate g mp nextW
    match res.2 with
    | none => reduceGates nextW gs (mp ++ [res.1])
    | some g' =>
      let recRes := reduceGates (nextW + 1) gs (mp ++ [res.1])
      (recRes.1, g' :: recRes.2)

def foldWires (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

private theorem getD_append_lt {α : Type} (xs : List α) (y d : α) (k : Nat) (hk : k < xs.length) :
    (xs ++ [y]).getD k d = xs.getD k d := by
  induction xs generalizing k with
  | nil => contradiction
  | cons a xs ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih k (Nat.succ_lt_succ_iff.mp hk)

private theorem getD_append_eq {α : Type} (xs : List α) (y d : α) :
    (xs ++ [y]).getD xs.length d = y := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact ih

private theorem getD_append_gt {α : Type} (xs : List α) (y d : α) (k : Nat) (hk : xs.length < k) :
    (xs ++ [y]).getD k d = d := by
  induction xs generalizing k with
  | nil =>
    cases k with
    | zero => contradiction
    | succ k => rfl
  | cons a xs ih =>
    cases k with
    | zero => contradiction
    | succ k => exact ih k (Nat.succ_lt_succ_iff.mp hk)

private theorem svGet_append_lt (mp : List SVal) (sv : SVal) (k : Nat) (hk : k < mp.length) :
    svGet (mp ++ [sv]) k = svGet mp k := getD_append_lt mp sv (SVal.c false) k hk

private theorem svGet_append_eq (mp : List SVal) (sv : SVal) :
    svGet (mp ++ [sv]) mp.length = sv := getD_append_eq mp sv (SVal.c false)

private theorem svGet_append_gt (mp : List SVal) (sv : SVal) (k : Nat) (hk : mp.length < k) :
    svGet (mp ++ [sv]) k = SVal.c false := getD_append_gt mp sv (SVal.c false) k hk

private theorem eval_sval_append (ws : List Bool) (v : Bool) (sv : SVal)
    (hlt : ∀ idx, sv = SVal.w idx → idx < ws.length) :
    SVal.eval (ws ++ [v]) sv = SVal.eval ws sv := by
  cases sv with
  | c b => rfl
  | w idx => exact getD_append_lt ws v false idx (hlt idx rfl)

private theorem getD_ofFn {α : Type} {n : Nat} (f : Fin n → α) (d : α) (k : Nat) (hk : k < n) :
    (List.ofFn f).getD k d = f ⟨k, hk⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa using hk)]
  simp

private theorem getD_ofFn_ge {α : Type} {n : Nat} (f : Fin n → α) (d : α) (k : Nat) (hk : n ≤ k) :
    (List.ofFn f).getD k d = d := by
  rw [List.getD_eq_default]
  simpa using hk

private theorem stepAnd2_spec (a1 a2 : SVal) (nextW : Nat) (wSmall : List Bool)
    (h1 : ∀ idx, a1 = SVal.w idx → idx < nextW)
    (h2 : ∀ idx, a2 = SVal.w idx → idx < nextW) :
    match (stepAnd2 a1 a2 nextW).2 with
    | none => (SVal.eval wSmall a1 && SVal.eval wSmall a2) = SVal.eval wSmall (stepAnd2 a1 a2 nextW).1 ∧
              (∀ idx, (stepAnd2 a1 a2 nextW).1 = SVal.w idx → idx < nextW)
    | some g' => (stepAnd2 a1 a2 nextW).1 = SVal.w nextW ∧
                 (g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2) ∧
                 (SVal.eval wSmall a1 && SVal.eval wSmall a2) = g'.op.eval (g'.inputs.map fun i => wSmall.getD i false) := by
  cases a1 with
  | c b1 =>
    cases b1 with
    | false => simp [stepAnd2, SVal.eval]
    | true =>
      cases a2 with
      | c b2 => cases b2 <;> simp [stepAnd2, SVal.eval]
      | w i2 => exact ⟨by simp [stepAnd2, SVal.eval], fun idx hx => by simp [stepAnd2] at hx; subst hx; exact h2 i2 rfl⟩
  | w i1 =>
    cases a2 with
    | c b2 =>
      cases b2 with
      | false => simp [stepAnd2, SVal.eval]
      | true => exact ⟨by simp [stepAnd2, SVal.eval], fun idx hx => by simp [stepAnd2] at hx; subst hx; exact h1 i1 rfl⟩
    | w i2 => simp [stepAnd2, SVal.eval, GateOp.eval]

private theorem stepOr2_spec (a1 a2 : SVal) (nextW : Nat) (wSmall : List Bool)
    (h1 : ∀ idx, a1 = SVal.w idx → idx < nextW)
    (h2 : ∀ idx, a2 = SVal.w idx → idx < nextW) :
    match (stepOr2 a1 a2 nextW).2 with
    | none => (SVal.eval wSmall a1 || SVal.eval wSmall a2) = SVal.eval wSmall (stepOr2 a1 a2 nextW).1 ∧
              (∀ idx, (stepOr2 a1 a2 nextW).1 = SVal.w idx → idx < nextW)
    | some g' => (stepOr2 a1 a2 nextW).1 = SVal.w nextW ∧
                 (g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2) ∧
                 (SVal.eval wSmall a1 || SVal.eval wSmall a2) = g'.op.eval (g'.inputs.map fun i => wSmall.getD i false) := by
  cases a1 with
  | c b1 =>
    cases b1 with
    | true => simp [stepOr2, SVal.eval]
    | false =>
      cases a2 with
      | c b2 => cases b2 <;> simp [stepOr2, SVal.eval]
      | w i2 => exact ⟨by simp [stepOr2, SVal.eval], fun idx hx => by simp [stepOr2] at hx; subst hx; exact h2 i2 rfl⟩
  | w i1 =>
    cases a2 with
    | c b2 =>
      cases b2 with
      | true => simp [stepOr2, SVal.eval]
      | false => exact ⟨by simp [stepOr2, SVal.eval], fun idx hx => by simp [stepOr2] at hx; subst hx; exact h1 i1 rfl⟩
    | w i2 => simp [stepOr2, SVal.eval, GateOp.eval]

private theorem stepNot1_spec (a1 : SVal) (nextW : Nat) (wSmall : List Bool) :
    match (stepNot1 a1 nextW).2 with
    | none => (!(SVal.eval wSmall a1)) = SVal.eval wSmall (stepNot1 a1 nextW).1 ∧
              (∀ idx, (stepNot1 a1 nextW).1 = SVal.w idx → idx < nextW)
    | some g' => (stepNot1 a1 nextW).1 = SVal.w nextW ∧
                 (g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2) ∧
                 (!(SVal.eval wSmall a1)) = g'.op.eval (g'.inputs.map fun i => wSmall.getD i false) := by
  cases a1 with
  | c b1 => simp [stepNot1, SVal.eval]
  | w i1 => simp [stepNot1, SVal.eval, GateOp.eval]

private theorem stepGate_spec (g : Gate) (mp : List SVal) (nextW : Nat) (wBig wSmall : List Bool)
    (hwS : wSmall.length = nextW)
    (hlt : ∀ sv ∈ mp, ∀ idx, sv = SVal.w idx → idx < nextW)
    (hmap : ∀ k, wBig.getD k false = SVal.eval wSmall (svGet mp k))
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (match (stepGate g mp nextW).2 with
    | none =>
      g.op.eval (g.inputs.map fun i => wBig.getD i false) = SVal.eval wSmall (stepGate g mp nextW).1 ∧
      (∀ idx, (stepGate g mp nextW).1 = SVal.w idx → idx < nextW)
    | some g' =>
      (stepGate g mp nextW).1 = SVal.w nextW ∧
      (g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2) ∧
      g.op.eval (g.inputs.map fun i => wBig.getD i false) = g'.op.eval (g'.inputs.map fun i => wSmall.getD i false)) := by
  have hlt_svGet : ∀ k idx, svGet mp k = SVal.w idx → idx < nextW := by
    intro k idx hk
    unfold svGet at hk
    by_cases hkl : k < mp.length
    · rw [List.getD_eq_getElem _ _ hkl] at hk
      exact hlt _ (List.getElem_mem hkl) idx hk
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hkl)] at hk
      cases hk
  rcases g with ⟨op, inputs⟩
  rcases hop with ⟨hop_mem, hin_len⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop_mem
  rcases hop_mem with rfl | rfl | rfl
  · rcases inputs with _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, rest⟩⟩⟩
    · simp [stepGate, GateOp.eval, SVal.eval]
    · simp only [stepGate, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, id_eq]
      exact ⟨hmap k1, hlt_svGet k1⟩
    · simp only [stepGate, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, id_eq]
      rw [hmap k1, hmap k2]
      exact stepAnd2_spec (svGet mp k1) (svGet mp k2) nextW wSmall (hlt_svGet k1) (hlt_svGet k2)
    · simp at hin_len
  · rcases inputs with _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, rest⟩⟩⟩
    · simp [stepGate, GateOp.eval, SVal.eval]
    · simp only [stepGate, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false, id_eq]
      exact ⟨hmap k1, hlt_svGet k1⟩
    · simp only [stepGate, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false, id_eq]
      rw [hmap k1, hmap k2]
      exact stepOr2_spec (svGet mp k1) (svGet mp k2) nextW wSmall (hlt_svGet k1) (hlt_svGet k2)
    · simp at hin_len
  · rcases inputs with _ | ⟨k1, rest⟩
    · simp [stepGate, GateOp.eval, SVal.eval]
    · change (match (stepNot1 (svGet mp k1) nextW).2 with
        | none => (!(wBig.getD k1 false)) = SVal.eval wSmall (stepNot1 (svGet mp k1) nextW).1 ∧
                  ∀ (idx : ℕ), (stepNot1 (svGet mp k1) nextW).1 = SVal.w idx → idx < nextW
        | some g' => (stepNot1 (svGet mp k1) nextW).1 = SVal.w nextW ∧
                  (g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2) ∧
                  (!(wBig.getD k1 false)) = g'.op.eval (g'.inputs.map fun i => wSmall.getD i false))
      rw [hmap k1]
      exact stepNot1_spec (svGet mp k1) nextW wSmall

private theorem reduceGates_inv (gs : List Gate) (nextW : Nat) (mp : List SVal) (wBig wSmall : List Bool)
    (hwB : wBig.length = mp.length)
    (hwS : wSmall.length = nextW)
    (hlt : ∀ sv ∈ mp, ∀ idx, sv = SVal.w idx → idx < nextW)
    (hmap : ∀ k, wBig.getD k false = SVal.eval wSmall (svGet mp k))
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    let res := reduceGates nextW gs mp
    res.2.length ≤ gs.length ∧
    (∀ g' ∈ res.2, g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2) ∧
    (∀ k, (foldWires gs wBig).getD k false = SVal.eval (foldWires res.2 wSmall) (svGet res.1 k)) := by
  induction gs generalizing nextW mp wBig wSmall with
  | nil =>
    exact ⟨Nat.le_refl 0, fun _ h => False.elim (List.not_mem_nil h), hmap⟩
  | cons g gs ih =>
    have hg := hfan g List.mem_cons_self
    have hgs : ∀ g0 ∈ gs, g0.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g0.inputs.length ≤ 2 :=
      fun g0 h0 => hfan g0 (List.mem_cons_of_mem _ h0)
    have hspec := stepGate_spec g mp nextW wBig wSmall hwS hlt hmap hg
    set vBig := g.op.eval (g.inputs.map fun i => wBig.getD i false)
    have hwB' : (wBig ++ [vBig]).length = (mp ++ [(stepGate g mp nextW).1]).length := by
      simp [hwB]
    simp only [reduceGates, foldWires, List.foldl_cons]
    cases hopt : (stepGate g mp nextW).2 with
    | none =>
      rw [hopt] at hspec
      have hres1 : ∀ idx, (stepGate g mp nextW).1 = SVal.w idx → idx < nextW := hspec.2
      have hlt' : ∀ sv ∈ mp ++ [(stepGate g mp nextW).1], ∀ idx, sv = SVal.w idx → idx < nextW := by
        intro sv hsv idx hidx
        rcases List.mem_append.mp hsv with h | h
        · exact hlt sv h idx hidx
        · simp only [List.mem_singleton] at h
          subst h
          exact hres1 idx hidx
      have hmap' : ∀ k, (wBig ++ [vBig]).getD k false = SVal.eval wSmall (svGet (mp ++ [(stepGate g mp nextW).1]) k) := by
        intro k
        by_cases hk1 : k < wBig.length
        · have hk1m : k < mp.length := hwB ▸ hk1
          rw [getD_append_lt wBig vBig false k hk1, svGet_append_lt mp _ k hk1m]
          exact hmap k
        · by_cases hk2 : k = wBig.length
          · subst hk2
            rw [getD_append_eq, hwB, svGet_append_eq]
            exact hspec.1
          · have hkgt : wBig.length < k := by omega
            have hkmgt : mp.length < k := hwB ▸ hkgt
            rw [getD_append_gt wBig vBig false k hkgt, svGet_append_gt mp _ k hkmgt]
            rfl
      have hrec := ih nextW (mp ++ [(stepGate g mp nextW).1]) (wBig ++ [vBig]) wSmall hwB' hwS hlt' hmap' hgs
      refine ⟨Nat.le_trans hrec.1 (Nat.le_succ _), hrec.2.1, hrec.2.2⟩
    | some g' =>
      rw [hopt] at hspec
      have hres1 : (stepGate g mp nextW).1 = SVal.w nextW := hspec.1
      have hg' : g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2 := hspec.2.1
      have hev : vBig = g'.op.eval (g'.inputs.map fun i => wSmall.getD i false) := hspec.2.2
      set vSmall := g'.op.eval (g'.inputs.map fun i => wSmall.getD i false)
      have hwS' : (wSmall ++ [vSmall]).length = nextW + 1 := by simp [hwS]
      have hlt' : ∀ sv ∈ mp ++ [(stepGate g mp nextW).1], ∀ idx, sv = SVal.w idx → idx < nextW + 1 := by
        intro sv hsv idx hidx
        rcases List.mem_append.mp hsv with h | h
        · exact Nat.lt_trans (hlt sv h idx hidx) (Nat.lt_succ_self _)
        · simp only [List.mem_singleton] at h
          rw [h, hres1] at hidx
          injection hidx with heq
          omega
      have hmap' : ∀ k, (wBig ++ [vBig]).getD k false = SVal.eval (wSmall ++ [vSmall]) (svGet (mp ++ [(stepGate g mp nextW).1]) k) := by
        intro k
        by_cases hk1 : k < wBig.length
        · have hk1m : k < mp.length := hwB ▸ hk1
          rw [getD_append_lt wBig vBig false k hk1, svGet_append_lt mp _ k hk1m]
          have hsub : ∀ idx, svGet mp k = SVal.w idx → idx < wSmall.length := by
            intro idx hidx
            unfold svGet at hidx
            rw [List.getD_eq_getElem _ _ hk1m] at hidx
            exact hwS ▸ hlt _ (List.getElem_mem hk1m) idx hidx
          rw [eval_sval_append wSmall vSmall (svGet mp k) hsub]
          exact hmap k
        · by_cases hk2 : k = wBig.length
          · subst hk2
            rw [getD_append_eq, hwB, svGet_append_eq, hres1, SVal.eval, ← hwS, getD_append_eq]
            exact hev
          · have hkgt : wBig.length < k := by omega
            have hkmgt : mp.length < k := hwB ▸ hkgt
            rw [getD_append_gt wBig vBig false k hkgt, svGet_append_gt mp _ k hkmgt]
            rfl
      have hrec := ih (nextW + 1) (mp ++ [(stepGate g mp nextW).1]) (wBig ++ [vBig]) (wSmall ++ [vSmall]) hwB' hwS' hlt' hmap' hgs
      refine ⟨Nat.succ_le_succ hrec.1, ?_, ?_⟩
      · intro g0 hg0
        rcases List.mem_cons.mp hg0 with rfl | hmem
        · exact hg'
        · exact hrec.2.1 g0 hmem
      · intro k
        have hk_eq := hrec.2.2 k
        simp only [foldWires, List.foldl_cons, vBig, vSmall] at hk_eq ⊢
        exact hk_eq

private theorem stepGate_eq_indep (g : Gate) (mp : List SVal) (nextW : Nat) (w0 w1 : List Bool) (g' : Gate)
    (hsome : (stepGate g mp nextW).2 = some g')
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (heq : ∀ k, (∃ idx, svGet mp k = SVal.w idx) → w0.getD k false = w1.getD k false) :
    g.op.eval (g.inputs.map fun i => w0.getD i false) = g.op.eval (g.inputs.map fun i => w1.getD i false) := by
  rcases g with ⟨op, inputs⟩
  rcases hop with ⟨hop_mem, hin_len⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop_mem
  rcases hop_mem with rfl | rfl | rfl
  · rcases inputs with _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, rest⟩⟩⟩
    · simp [stepGate] at hsome
    · simp [stepGate] at hsome
    · simp only [stepGate] at hsome
      cases hsv1 : svGet mp k1 with
      | c b1 =>
        cases b1 with
        | false => simp [stepAnd2, hsv1] at hsome
        | true => cases hsv2 : svGet mp k2 with
          | c b2 => cases b2 <;> simp [stepAnd2, hsv1, hsv2] at hsome
          | w i2 => simp [stepAnd2, hsv1, hsv2] at hsome
      | w i1 =>
        cases hsv2 : svGet mp k2 with
        | c b2 => cases b2 <;> simp [stepAnd2, hsv1, hsv2] at hsome
        | w i2 =>
          have e1 := heq k1 ⟨i1, hsv1⟩
          have e2 := heq k2 ⟨i2, hsv2⟩
          simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, id_eq]
          rw [e1, e2]
    · simp at hin_len
  · rcases inputs with _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, rest⟩⟩⟩
    · simp [stepGate] at hsome
    · simp [stepGate] at hsome
    · simp only [stepGate] at hsome
      cases hsv1 : svGet mp k1 with
      | c b1 =>
        cases b1 with
        | true => simp [stepOr2, hsv1] at hsome
        | false => cases hsv2 : svGet mp k2 with
          | c b2 => cases b2 <;> simp [stepOr2, hsv1, hsv2] at hsome
          | w i2 => simp [stepOr2, hsv1, hsv2] at hsome
      | w i1 =>
        cases hsv2 : svGet mp k2 with
        | c b2 => cases b2 <;> simp [stepOr2, hsv1, hsv2] at hsome
        | w i2 =>
          have e1 := heq k1 ⟨i1, hsv1⟩
          have e2 := heq k2 ⟨i2, hsv2⟩
          simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false, id_eq]
          rw [e1, e2]
    · simp at hin_len
  · rcases inputs with _ | ⟨k1, rest⟩
    · simp [stepGate] at hsome
    · simp only [stepGate] at hsome
      cases hsv1 : svGet mp k1 with
      | c b1 => simp [stepNot1, hsv1] at hsome
      | w i1 =>
        have e1 := heq k1 ⟨i1, hsv1⟩
        change (!(w0.getD k1 false)) = (!(w1.getD k1 false))
        rw [e1]

private theorem reduceGates_len_le (nextW : Nat) (gs : List Gate) (mp : List SVal) :
    (reduceGates nextW gs mp).2.length ≤ gs.length := by
  induction gs generalizing nextW mp with
  | nil => exact Nat.le_refl 0
  | cons g gs ih =>
    simp only [reduceGates]
    cases (stepGate g mp nextW).2 with
    | none => exact Nat.le_trans (ih _ _) (Nat.le_succ _)
    | some _ => exact Nat.succ_le_succ (ih _ _)

private theorem reduceGates_eq_len_indep (gs : List Gate) (nextW : Nat) (mp : List SVal) (w0 w1 : List Bool)
    (hlen : (reduceGates nextW gs mp).2.length = gs.length)
    (hw0 : w0.length = mp.length)
    (hw1 : w1.length = mp.length)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (heq : ∀ k, (∃ idx, svGet mp k = SVal.w idx) → w0.getD k false = w1.getD k false) :
    (∀ k, (∃ idx, svGet (reduceGates nextW gs mp).1 k = SVal.w idx) →
      (foldWires gs w0).getD k false = (foldWires gs w1).getD k false) := by
  induction gs generalizing nextW mp w0 w1 with
  | nil => exact heq
  | cons g gs ih =>
    have hg := hfan g List.mem_cons_self
    have hgs : ∀ g0 ∈ gs, g0.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g0.inputs.length ≤ 2 :=
      fun g0 h0 => hfan g0 (List.mem_cons_of_mem _ h0)
    simp only [reduceGates] at hlen ⊢
    cases hopt : (stepGate g mp nextW).2 with
    | none =>
      exfalso
      simp only [hopt] at hlen
      have hle := reduceGates_len_le nextW gs (mp ++ [(stepGate g mp nextW).1])
      simp only [List.length_cons] at hlen
      omega
    | some g' =>
      simp only [hopt, List.length_cons, Nat.succ.injEq] at hlen
      have hv : g.op.eval (g.inputs.map fun i => w0.getD i false) =
          g.op.eval (g.inputs.map fun i => w1.getD i false) :=
        stepGate_eq_indep g mp nextW w0 w1 g' hopt hg heq
      set v0 := g.op.eval (g.inputs.map fun i => w0.getD i false)
      have hw0' : (w0 ++ [v0]).length = (mp ++ [(stepGate g mp nextW).1]).length := by simp [hw0]
      have hw1' : (w1 ++ [v0]).length = (mp ++ [(stepGate g mp nextW).1]).length := by simp [hw1]
      have heq' : ∀ k, (∃ idx, svGet (mp ++ [(stepGate g mp nextW).1]) k = SVal.w idx) →
          (w0 ++ [v0]).getD k false = (w1 ++ [v0]).getD k false := by
        intro k ⟨idx, hidx⟩
        by_cases hk1 : k < mp.length
        · have hk10 : k < w0.length := hw0 ▸ hk1
          have hk11 : k < w1.length := hw1 ▸ hk1
          rw [svGet_append_lt mp _ k hk1] at hidx
          rw [getD_append_lt w0 v0 false k hk10, getD_append_lt w1 v0 false k hk11]
          exact heq k ⟨idx, hidx⟩
        · by_cases hk2 : k = mp.length
          · subst hk2
            rw [← hw0, getD_append_eq, hw0, ← hw1, getD_append_eq]
          · have hkgt : mp.length < k := by omega
            rw [svGet_append_gt mp _ k hkgt] at hidx
            cases hidx
      have hrec := ih (nextW + 1) (mp ++ [(stepGate g mp nextW).1]) (w0 ++ [v0]) (w1 ++ [v0]) hlen hw0' hw1' hgs heq'
      intro k hk
      have hk_eq := hrec k hk
      simp only [foldWires, List.foldl_cons, v0, hv] at hk_eq ⊢
      exact hk_eq

theorem essential_drop {n : Nat} (i : Fin (n + 1)) (b : Bool)
    (f : (Fin (n + 1) → Bool) → Bool) (g : (Fin n → Bool) → Bool)
    (h_eq : ∀ x : Fin n → Bool, f (insertBit i b x) = g x)
    (x0 x1 : Fin (n + 1) → Bool)
    (h_diff : ∀ j : Fin (n + 1), j ≠ i → x0 j = x1 j)
    (h_ess : f x0 ≠ f x1)
    (y0 y1 : Fin n → Bool) (h_nc : g y0 ≠ g y1)
    (m : Nat) (h_sub : ∀ t : Nat, HasCircuitSize n g t → m ≤ t) :
    ∀ t : Nat, HasCircuitSize (n + 1) f t → m + 1 ≤ t := by
  rintro t ⟨C, hC, hsz, hev⟩
  set res := reduceGates n C.gates (initMap n i b)
  have hfan : ∀ g0 ∈ C.gates, g0.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g0.inputs.length ≤ 2 := hC
  have hinit_hlt : ∀ sv ∈ initMap n i b, ∀ idx, sv = SVal.w idx → idx < n := by
    intro sv hsv idx hidx
    simp only [initMap, List.mem_ofFn] at hsv
    rcases hsv with ⟨j, rfl⟩
    by_cases h1 : j.val < i.val <;> by_cases h2 : j.val = i.val <;> simp_all <;> omega
  have hinit_map : ∀ x : Fin n → Bool, ∀ k,
      (List.ofFn (insertBit i b x)).getD k false = SVal.eval (List.ofFn x) (svGet (initMap n i b) k) := by
    intro x k
    by_cases hk : k < n + 1
    · rw [getD_ofFn (insertBit i b x) false k hk]
      unfold svGet initMap
      rw [getD_ofFn _ (SVal.c false) k hk]
      unfold insertBit
      dsimp only
      by_cases h1 : k < i.val
      · simp only [h1, ↓reduceDIte, ↓reduceIte, SVal.eval]
        exact (getD_ofFn x false k (by omega)).symm
      · by_cases h2 : k = i.val
        · simp only [h2, Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte, SVal.eval]
        · simp only [h1, ↓reduceDIte, h2, ↓reduceIte, SVal.eval]
          exact (getD_ofFn x false (k - 1) (by omega)).symm
    · have hkge : n + 1 ≤ k := Nat.le_of_not_lt hk
      rw [getD_ofFn_ge (insertBit i b x) false k hkge]
      unfold svGet
      have hkge2 : (initMap n i b).length ≤ k := by simp [initMap, hkge]
      rw [List.getD_eq_default _ _ hkge2]
      rfl
  have hinv : ∀ x : Fin n → Bool,
      res.2.length ≤ C.gates.length ∧
      (∀ g' ∈ res.2, g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2) ∧
      (∀ k, (foldWires C.gates (List.ofFn (insertBit i b x))).getD k false =
        SVal.eval (foldWires res.2 (List.ofFn x)) (svGet res.1 k)) :=
    fun x => reduceGates_inv C.gates n (initMap n i b) (List.ofFn (insertBit i b x)) (List.ofFn x)
      (by simp [initMap]) (by simp) hinit_hlt (hinit_map x) hfan
  cases hsvOut : svGet res.1 C.output with
  | c bv =>
    exfalso
    have hy0 : g y0 = bv := by
      have h0 := (hinv y0).2.2 C.output
      rw [hsvOut, SVal.eval] at h0
      rw [← h_eq y0, ← hev (insertBit i b y0)]
      exact h0
    have hy1 : g y1 = bv := by
      have h1 := (hinv y1).2.2 C.output
      rw [hsvOut, SVal.eval] at h1
      rw [← h_eq y1, ← hev (insertBit i b y1)]
      exact h1
    exact h_nc (hy0.trans hy1.symm)
  | w outIdx =>
    have hlt_len : res.2.length < C.gates.length := by
      by_contra hnot
      have hle := (hinv y0).1
      have heq_len : res.2.length = C.gates.length := Nat.le_antisymm hle (Nat.le_of_not_lt hnot)
      have heq01 : ∀ k, (∃ idx, svGet (initMap n i b) k = SVal.w idx) →
          (List.ofFn x0).getD k false = (List.ofFn x1).getD k false := by
        intro k ⟨idx, hidx⟩
        by_cases hk : k < n + 1
        · rw [getD_ofFn x0 false k hk, getD_ofFn x1 false k hk]
          have hne : (⟨k, hk⟩ : Fin (n + 1)) ≠ i := by
            intro heq_fin
            have hki : k = i.val := congrArg Fin.val heq_fin
            unfold svGet initMap at hidx
            rw [getD_ofFn _ (SVal.c false) k hk] at hidx
            dsimp only at hidx
            by_cases h1 : k < i.val <;> simp_all
          exact h_diff ⟨k, hk⟩ hne
        · have hkge : n + 1 ≤ k := Nat.le_of_not_lt hk
          rw [getD_ofFn_ge x0 false k hkge, getD_ofFn_ge x1 false k hkge]
      have h_eq_out := reduceGates_eq_len_indep C.gates n (initMap n i b) (List.ofFn x0) (List.ofFn x1)
        heq_len (by simp [initMap]) (by simp [initMap]) hfan heq01 C.output ⟨outIdx, hsvOut⟩
      have hf0 : f x0 = (foldWires C.gates (List.ofFn x0)).getD C.output false := (hev x0).symm
      have hf1 : f x1 = (foldWires C.gates (List.ofFn x1)).getD C.output false := (hev x1).symm
      exact h_ess (hf0.trans (h_eq_out.trans hf1.symm))
    let C' : Circuit := ⟨res.2, outIdx⟩
    have hC' : FanInTwo C' := (hinv y0).2.1
    have hev' : ∀ x : Fin n → Bool, C'.eval (List.ofFn x) = g x := by
      intro x
      change SVal.eval (foldWires res.2 (List.ofFn x)) (SVal.w outIdx) = g x
      rw [← hsvOut, ← (hinv x).2.2 C.output, ← h_eq x]
      exact hev (insertBit i b x)
    have hm : m ≤ res.2.length := h_sub res.2.length ⟨C', hC', Nat.le_refl _, hev'⟩
    have hszC : C.gates.length ≤ t := hsz
    omega

def rows : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]

def F : List (List ℕ) := enc2 4 4 (rowFun 4 fn2) rows

def c_Kw_0 : List Nat := [
0x40000000e4090047e098000000047c0000e38000224000076871800017b00008f42f400011e000000000000008ec00023a000000047217911c07140002370e208d846a0000e184d838417800007042ee00011a000000000009a88cc00023200008c41d8230117844445c22d0bb001c02e031012000800600c00400b000c00f,
0x41de000000000015024b0000928000000000000000000000000004920000c000004900ba0000000000137123829c000000000091848a03f12205fc00000000003b810e000000000000024300007381a01cd000000000000012100000fe000000090422809a089833c00017e0e605f42f80000e587283920990000000000000,
0x40a6000000000000000012c0000000000019800000000000002f44ae000000000006400000004e40be13805e09581761d205587440001d00c2073c30600012a89504a618212903c0000000000000000000000000004a200012800001a20aa000000000024f000093849a000000093030200005480000000000000000000000,
0x40001d700007584bc00009f00001e2000000045811218504d834c100000000000000008800004f400000009e000000000012e800009000000000000000000000000000000000000000000000000000001d509d80000000d200000000001d40e984544b8040000000000000002a096c00002812d00000000000000964274047,
0x400000003089a40301890c4000000000000000000c00000c38000000000046800000000013401d03b406b0000000000000046000000026707a061809214108c03cc22e14000009984ca1d909f89904c626213080003b026007901541160ad045004c00000000000000000000000000000000000000000025f00000001580d4,
0x400026d027877003c000000000000000000000000000f60000108000000000000000000000000001220000c60000120000000000000000000000000000000000000000000000000000000000003d4000075000000000018b00009b000026b0478000082000000062800000000009a80d81db00a000000008e0000000000000,
0x4000000000078031c0000000000000000000000000000000000003be27613a89d04e627200009c40000000a180000ac000000000000000013800003bc1421378188000000000000000000000000000000000000000000000000000000000000002b8000092000000000000000009b80001dd0c680000000000000000000000,
0x4234283141000032600000005143cc0000000a0450000000009fc3ca1e40f189f800027d13e09ec4f40000000000000119000000000000000000000000000f1000000000000000000000000c9000032200000003e40000000c800003c2000000000000027913c00000000000c7800000027700005100000f800000000000f7,
0x40000000000000000000000000000014800000001f60000000a243d6000000000000000003b000028e000000000000011c1440a1c00000000000000001ea0f4800000000000000000000000000000000000000046c1ac00014300000002850f4051800019400000000dc28400001b4000000000079c1f409306a8000000000,
0x400000000002f80001f107e8000000291000000013e2900f80278000077000000005a0000410a3c000029000000000028e03800001f8058037800000000006b800051a00000000000c60000000250000195000000000000002b800010228c1458000000000000000013a28a00007bc3dc1ed0f6000000009c0000000000000,
0x43e400014c000000000000000001b20790cb8524000000000014000000000000000000000000000000000000028000029700000001fc2960000000000000000000000000000000000f000014a800052800000000000001960000a4c000292000000000000006c0000000000032000000000000000000000000000000000000,
0x400007a0000a8c00000000000000002a20000a8404a0000fc80000000000000a8000000000287e0298000000000000029f0000000000000005800053c0000000a74538000000000001a0000a58000000000000000053600000000543ee0ff000000000000000000003ec00000c87d429400014d00003e82990f98000000000,
0x400000000000000000000000000000000000000000004a0000a940000000000000000000000053823a0000ff80000001fe0fe87f000000000507ec29a000000000000000000000000000430000000000000000000000000000000000760000fd00000000001520000000000000000000000000000000000000000000000000,
0x43382061028acc00019b00000000001520a88ac81b62b100004003340000000000560000090800000000000006643300001578ab80000000a8000000000015688100000001018480000000000000005407105f8000000000101053c0002ac06d00005560001550000000000000000023e20100004780002001548aa054e2a6,
0x457c154000000000000009182bc0000000000000000000000000000020a000000057a00000000005780a11048aec00000000000000000000000ae841019e000054c1ba00000000000002b900000001b81220000000000000000000000020715c00000000000000adc000000000000056c2b5000067400000015a0000000000,
0x400000000000000002c800000002502c7163000024e12616280000002c400000000001a105880002ae00000001140ca15600000000000000000b0c00000000001ec1060000d000005841010928b040000000000000000000160030433e2bf00000000340440600000000000105837806a00000000001600000920000000155,
0x40002d20330b4434a0000d20b402b20a2059868c000000107000059e00006185600000000000000000000000000000020d000000025800000000003440c200000000000000000b3800020c000000059a00000002541be12b00000000000000000000254129166000000000016580005942c905900000000000000000000000,
0x4000000000016c0982d9000000000000000000000000000000000000000000000025a00000000001c20e0000000000010300008405b004602d0b5c00000016b00b80780840000b545a8000000040800000000000e0056000000000000004b01b883c000000000000000000002c80d834c00016980000fa15a00001f00e4000,
0x403801f084000000000005a857000001b010800000000010a8b780000000000b740002140ad8314148000083884c20c0e301c808000000000000000000000000000000000000000020a00000000001680a30820b7000000000006a00000000d38b6c1c400000004b809a0c40000b68000000000000042405c1088000000000,
0x4000000000000000000005b81a014a000000000000000000000f40741ac000000000000000000000000000000000000000000000010a00000000003560e410b000000007e00000000000730630000354000000004002c04e00000000000000000098000000000019c16c000000000000001101a042400000000006a4000000,
0x400000000000002ce1b100000000001660b28864000000000059043000000000002c61300b105842c015f17100000002e100000000000c90640578000000170000000000006384bc0000000000000000000000000000000000000000d200000000002ba1b00d7800000021700000000001ae16f800035a00000000bc03a05d,
0x410c000072809c00200404b0ba80a22e90000ba000000000000005ce0000000000000000000000000000000000005cc00000000000000000000b9400000000000005c800000000000000001718000000000000000043a0000000000000000000000000000000000004380000000000000000000086c000000000000000021a,
0x421617017e0bec5f42f907506e43700e908504c8000000000000000000017c0bdc5ec22311106dc1940e80b781781ce1b605c85b8442000000000000000017a88805e81b505c06d03661b20b683985e616c17901485e200e00005ac43e0230350bc05de16a05308782622ee00000002d22ed1760bac0000000b40088012030,
0x44581720b884381980000000000000000000000000022b11508a461a228000000061822711306ec07c0cb000000000000000000000000000dd089444830b1850c240000000868000000000000000000000000000000003081838c180003051820000606000000000000000000000000003021808c005fe2fe17e80482180eb,
0x400000000000000000ce000000000000000000000000000000000000000000000000000000000000000000df83340000000000000000000000000062800000000006260000000000000000000000012e000000000000000000000000000001890000000000188800062000000000000001be18785cc21e1330de800061c1bc,
0x40000000000000000000000000000013400000000000000000000000000000000062c31500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x46360000000000000000000000000031a000000000000000000000000000000000000000000000000000000000006321c00ba800000000000000000000000000c6000000000000000000000000000000000000000000000000000000000000ba04400000000000000000000000000000000018b80000000000000000000000,
0x8c70000000]
def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 13 c_Kw

def c_P_0 : List Nat := [
0x414800705080f013e0662e10a8cb7229c15605d435e16b1598bc835a0511588bc435600d1578bc07601b01dd887036213015a8874f76168051856c75612f3140578c4615f18701c000c05038f0294c4a1601a1010c0740e43a905a4c4e1611bb05640dc1673158598c3a16330d8588c4216530f85900007871530aa055431c,
0x413e0660d48c1cb7429e2dc8a6c55431c0d785ac35a0510d580347601b01d988643621303dd85a014615b1d584bcc5015e311857c61c0700030140e3c0a5312858068404301d0390ea416931385846ec159037059cc5616630e858cc361623108594c3e1640001e1c54c2a818e808c3521170d385c034a10d0d1832c95c0b4,
0x460c1a718216f453e5b614d0aa063a1af0b586b40a21ab0068ebc4303b410d06c42607bb0b4028c2b63ab09798a02bc6230af8c380e00060281c7814a6250b00d0808603a0721d482d26270b08dd82b206e0b398ac2cc61d0b1986c2c46210b2987c2c80003c38a986380230d383c834a10d0d1832c95c0b4052001c14200f,
0x46061a518116fc5425b40fa8a986381b10981eec2d00a30ad8ed84363ad10b8eac25e6280af188c2be30e03818942c01ab00680180a0342021989c2c21ad0289c7814a03a0720dd82b21af0b59d482d206e0b3987c2c86210b2986c2c461d0b198ac2cc0003c38c740461a508b068c1964ae05a029000e09f03902840201a9,
0x46420001d78c9c42e628190800075a32609798a06420001d58c9443a7bb190000056a3240981eec6400000d88c8c5da7bb19000001463221741eec6400003140c845dc78718e8000f763201761e1c63a00013f8c7c5d678718e80002f631e1751e1c63a0000378c701684af09f829000e1a2011827c3540a100d86a460a1a7,
0x441e27b10689e84162790000848a6832117398a06420001e40cc85cc628190800078c33117298a06420001e10cc05c8628190800078032f17198a06420001df8cb85c4628190800077a32d10e18a06420001dd8cb0436628190800076c32b10d18a06420001da0ca843262819080007663290d818a06420001d80ca0430628,
0x441410719b002c21a23a083889421630b08488988402b6004003800619b2918638420030000001821c21218d801041420c18e083866a00e0018ad401222621008e400000600208306385250848cd040e4270e2802001c106005800c33610d0da042c3641090b6148c4ec10f000000064471e0030c6c00820b19980c042227c,
0x421223e08688e08540a020f081400010e1938c6c20c10a0018cd401c00309180240524300e5904c220007038001415e00018714d465810b19a00a40100b7209844021400b0848cd021a21f29209dc41c33508780004260260838cd800e0700000c38e3c31b002082841831c19b8038006205004889483e1c40000018636004,
0x40e0213013000061c31018b0c8064471e1938c6c67600b08684442120ec213837000800e0018cd420e3390048ce021e0000000c4062c3201911c7800c32718d8428674336002847c4160e520a03ac00031038f00186360080838ce401610d0e104244781070e290681b442415c109840e00018b0c8064410e085002467000b,
0x42e81702488cf80021770ea05d427416f06885ec63c00018d05e02e01722438cf40021770e905d422817101f85ec63c00018c05e02e416e2428cf000217709c85d408c17302905ec63c00018a05e02dc1702408cdc4f052415a0840060002007083c16e31c19b8014332009014883436620b0d9106826a4130880428674007,
0x42e634201581ac0b206d01b121407e47e01901bc6380001bd0e040e01711a080ac0da035035837c8f80312438cf42dc0010bc8cfc0de31c0bd8c7800037818d0e0c0e01760ba05c82e034000309f460227b18009e45fe27717f09d45fa27317e09fc63e78718e80000e017919f80042ee25d0b984f42f631e0000c902f016e,
0x40001441b088f827c1400a100f468c06501e08808c818209d00082862210a085b827e1b509e85b428a0080001d486c223f1a2805848e28912287b84861ed12087b047e1eb000092065a5681a2005848e27e12287904861e3120878847e27d0000c3849054b1a180ac0da03b03580a890402724081480de31c0000df86fa070,
0x421a0cd0858330212096087800000031018b0c8064432b38f001848c14209d8d2001c003057001423e42f04c10501d6106005802467010d066842c19810904b04e800413d05c00f468c14311105041ce13f073043c00014500408fc68a75305280006203161900c8865671e0030d8448c2411a387382780022328194276227,
0x489a08601b81e800003a1a48908aa013f1a600042de0310bb83c42ea08a23e80d492e1050bd8c780003781c90cac2f01700b901b46960d30b70cdc9240a224000a800037d0bc05c071e3140358d280161070bc84241d8425090909c1b80001900c8821c10a086001469200e00182b800a11f21782608280eb083002c012338,
0x46603b61958efc65c3bd1968ecc6523ad19300001422b30d58c380d616f1a7800827a1ce09d860800014409f05082804641a307402843462328194282229000051065a36111f091027c03d1a70b0c8a20a601c001427800201e8d1807602f0a2802047e3450001d486c234d2aa050827403609f050069a00501c8b0807a228,
0x496201e18b804c96e0151908104982067191807498601c38f80347843301db0cac77e32e1de8cb47663291d68c980000a115986ac61c27d03580dc27635019d8c9812231a03a13180d04ba042172c0925bf03c8e3c14438306f924c1a64870688c440d44b100f0c5c0264b700a8c840824c10338c8c03a4c300e1c7c01a3c2,
0x483a35300085e427017505d85c41741770c205cc1a416f00911e80f848e070925814617b18f00006ec38a1c90c886840711a900082862400a0844c27e09909e84482760ce0000c382884471a88cec64c09118d01d098c06825d0210b960492df81e471e0b31c18380b2e09f2c582f46b60c11a784948be0a922982e462206a,
0x401202920d04d482611000381c000030e18b00082163560bb04286a64180cb90702a010704c10b815c00019584386323150018d5421c03c00285e000203710505d417617105d05dc30817306905bc0243421a911e80f848e070925814617b18f00006ec38a1c90c8807454a01c01c46a800b08688d8212235000043820c10a,
0x40000a11598e4835630e19585c06fa35405f80e06a83421a900006ec38a1c90c8807454a22301c46b21b1084002c4180300868700216176108877c41e18d20c065ca3819808780004260260001c78006106004082862a358088843069242706e001001c00919c042c6ac007038000061c3161900c8821c0021ab803800a199,
0x40da34b0b98d086f20142da806c6fe0042dd803c62a3581058460a64122004855020e09821702b80043570878000642041260819c62e01325b80542f233f0388d6488e3510a28020a96343124808407602f3a98294e3e00d191807498601c1c58024b8e02e1bb8060b6601a0378c707563251df8cb87663291de8cb475a326,
0x415c0021ab911c6a254b1a1892404214500400ec05e753052884c04c10f0001c7c01a32a0308c8c03a3210208c5c02630f02412dc02a4c1033930c03837700c16cc03437b00616dc02038b004971c05c3b41950ec06503bf1970ebc64e3ab1928ef465a3b3194800095c0a12658acc7241ab1a78cdc2de34f24000a80d402b,
0x41f627902b89dc0dc59b071161006e06a01581b406c27507409cc21249604491f806427f18f81bc63878718e80006f43921af8c500e037d0b88d5006020f05b884428620d07b84286a65200a890702a031802012e00fa5bd0120e046821701aa0df00145b801281c46b24b500b8c546b020b08c00242a810704c14c824442e,
0x400414105384f419e13b03f115c16244b092112418003800280dc0f455107c891819471f028001c2400000d50d1068c35215700e828831401e05d84f434909f05086b431412303282740020a18c6827a13313a001827e10f0a085d028a00813f8c7c0001aa3a90ab8e3c1780bb05bc4ec27813d09c84f835900309f41b027b,
0x40de27c1ac89cc26227b07d89e40ae27703705b866e17709c961006e48001501a805606d1a585c46a81731a1051401071f028001c2401431ad85e467e78718e81bc6380001bc0de86fc3920d50d1068c3521af9d4855c03a1958c500780701be8d7002c24717b89145ec24317a890444423f11089240420003a900f028635b,
0x40da10513c842c4ee0ea13a84284e616f24b03c42ec3540378c704fe31f3c38c740003920d50d1068c3521af9d4855c03a1958c500780701a489e86b434c1218174aa20f909f0d6848c0ca0a28020e3e050003848028635b00006a86883461a91d4855c03a18a00f069227a0bb0d5069824302e95441f213e1ad0918194348,
0x464a0000508acc7241aa0d68d086be32b18a0c386be0010b882e82f21150b780482ee1370ba82ec2e60d223d01f091c0e124b028c2f631e0000dd87143921ab0c380e235e00b091c1f224306a000049031411f09004885511ae801406e15701c83008c60ef22401f80003441af80e807813b1aa0388b340d803500ac4f8006,
0x46b817919f81c46bc13b1aa050c6b603d00c911c6a237700c16cc03437900a16d403637b00616dc02037f00216ec01e38b004971c05c34503992c403c34702f92cc06635304812fc072357027130c0382af08600ec0861450041d4c0a217b18f01bc63878718e8ec06507bb1900efc65c3bb1960ebc64e3ad1930ecc6523ab,
0x427635401d810c68a07325880782f631e0378c707603281d68c98f763201dd8cb075e3271d98ca475632500002845663920d506b468435f1958c500781760380d7821e13e00104f42661410ba05b800217504505cc158171044925c1c406a01581b442427d14685dc02259a0cb16141f627a1ad0d200c04b401296e401437d,
0x465631401e05d86c000209e84cc27e10f0a085d02dc0010ba82282e60ac0b8822492e0e203500ac0da07b13e8a2cb341962bf0a284f435a1a401809680252dc80286fa35c0bc8cfc6ee0182d980686f20142da806c6f600c2db80406fe0042dd803c68e05f25980cc6a609025f80e455e10c0a2802061c35f0a18d6cea6051,
0x46bc14500409240421431ad80006a475201d0c5007813a09e0d246c200501c82c406e08222b029c89a0ed0000d4807403c1a485046bc0010ba82ec2e20ba0bc84542e60d20b780488f407c247038492c0a30380d786ee0182d980687160092e380b86ae04e26180702f631e1df8cb875632500002845663920d506b468435f,
0x4e3e0501870d7c00e1201d80ca0f0e31d3dd8c8077632c1d78c9c75a3261d98ca40000a11598e483541ad1a10d7c65631401e0d886c410d117000021c4131b200c042227410789cc41a27210589c400021228b8d8c01610b088042445a107116000021c10c2098d886ba245049154069824302e89041cc23f0da84f8004141,
0x4e3e050003848028a0083a981440000a11598e483541ad1a10d7c6563141ad01809680251a48d68b7200a13d80446fa35c03884c82ec3601bc8050b6a01b1bd8030b6e0101bf8010b7600f1a281cc96201e1a3817c9660331a9824097e0393a9814455e10c01d810c01000e00282f8826364087800000620128b8d8c426026,
0x46543b01940efc65c3bb1960ecc6523af1938eb464c3ab19280001422b31c906b468432b01e05046be0020a1895028211309f826427a11209d83388c61a222300640003421af851065603d1ae000828211309f826427a11209d833888c0190a186f0078362004003800a0be2098d9000620128b8d8c61c35f109809821e000,
0x425434f0928d341605b801280d800a4b5030091802c0390588d246bc2450db090c19224107388fc2dc45a0c0115814e4530bf914426c37700c16cc03437900a16d403637b00616dc02037f00216ec01e38b004971c05c35304812fc072357027130c03803b02189240427530289e1c63a17b18f09fc63e06f18e0ed86563b4,
0x44e616f24b03c490025813f8c7c0de31c3c38c740003921958c5469037d0bb8d8002217600089e800c27314805bc1a227503b09f40de27902b89dc0dc17502316281c048606f962008a58401b920005406a01581b46961711a085cc68417919f8e080f238001201c46a45be04216f00fa32303a92ec1e84b90470df001455f,
0x463c3b01940efc65c3b31948ebc64e3ad1930eac64a0000508acc7241ad1958c5470238f1a40d9400216f06985d408c492051120005406a01581b46961711a085cc68417919f85ec63c06f18e00006f037a1bf0e486563811c78df42ec0701b101bcb0803713e00180d402b13d80440da1050388b4c4f210b13b83a84ea10a,
0x40b248508a01a805617400081b469617919f81bc63817b18f00006f03921958e040e01700bb05b82e436200085d417617105d05e422a17306905bc02447a03e12381c249605181c06c41771b00df00145b801292d40c037700c16cc03437900a16d403637b00616dc02037f00216ec01e38b004971c05c357027130c03817b,
0x403803b021892404275302889fc63e78718e81bc6383c21980ed06543bf1970ebc64e3b31948eb464c3ab19280001422b31c906b468432b18a80f027a36700309ec32c27d04f09e413a59b071162008a06a01581b407627707489d43702730db925815848201389fc63e06f18e1e1c63a0001bf0e4865634c1c081c02e6366,
0x468217919f81c46a432303a891802c24306a15400f43481b28e3809238001217280d05bc03e891428c4c705692e411c55f0950d6c18234d05800d800a039092090417023f0b6917c1a045a054114414c44a0678ddc0305b300d0de40285b500d8dec0185b70080dfc0085bb0078e2c0125c70170d1c0be4b30198d5c09c4c3,
0x46380001bc0de86fc3923a90cac27e3481be85d80e034b08785b800227d03785d408c58401b920005406a01581b469617919f85ec63c06f18e00006f03923a90cac27e3481be85d80e01720b80d4800c27b00889dc1d41761b109cc52a16f06989f413c27904e89d40ec596059924814458802281a805606d1a585cc6cc171,
0x4b6601a1bc8050b6a01b1bd8030b6e0101bf8010b7600f1c58024b8e02e1a281cc96201e1a581ac96e0151ab813898601c01d810c28a0083a981442f631e1d80ca077e32e1d98ca475a3261d78c9c75632500002845663920d506b468435f1958d4806e06a01596140de06d01b09f02e647e01905c06a41731a105e467e06f,
0x417617105d05e422a17306905bc02447a03e12381c249605185ec63c0001bb0e287243560bb01c46960010ba82ec2e20ba0bc84542e60d20b780488f407c247038492c0a30380d2c2ee3601be0028b7002525a818069208201b001407206422700f889a08609f000827a3670a08d7c2763540a18d6c07a35c18a0d686ee018,
0x40000a11598e4835a3421af81c02ea36200280e424803d00c912819e44708900ec0860001a10d1806c13d1b0006407835e223844c0760430000d086a43490a08d7c03203c1aa111c19c03b02180006843441af84ec6b800209d83bc27a0a60a083b427e086231055c8a00b0226020800035f0a2050869234d01b8d68002175,
0x469808e1a4018097007d0a18c6c9680252de80904fa0d82dc80287020592cd83886fa02a03500ac0da04b24b022891404724284509020461c380e8b8603c1a3817c9660331a581ac96e0151a9824097e03901d810c28a0083a9814427635c1a281cc96201e0bc8cfc76832a1d80ca00de31c1d68c9877632c1d98ca475e327,
0x427a0d00a085fc8bc0c1229049400014409d0d6c69e13e0a100dc6cc09b1230328acc0c213d852006c0052cd036028625301c819007a01913e043c8c418122700f888e09901d810ce3e050003854c0001aa1a10d286be7521570ca82ec1780b784fc6ca00501c819007a01922700f888e09909f000827a3600a08d7c06e35a,
0x4ea403a19500f028236a001050422613d089000028813a0a104f888e369007001417c0030a70c386a20090de111803203c1ad85140104131b2043c0005171b1884c04c71f0280000684752003050c6d000501c837807a20c22d06008bc24f0a0000827a36001b8d980760430000d0868c3560a204e86b634f09f05086ce002,
0x455e10c01d810c28a0081248084e3e05009d8d7068a0732588078286368003854cea60510bc8cfc7603280bd8c7875a3263dd8c8077e32e1dd8cb075e3271d98ca40000a115986a835a3421af8ca82ec0700ba05c027c36b061159c136036002891802c039058891436c24306489041ce23f0b7115814e24901080006a435f,
0x476632900002845661aa0d68d086be32a0bb01c02e81701b600286fa3422dc00942e400125a81802de1331a481e84fa0d82a88350b3614812100584f40ca122851848e09b2af84a8acc0c212082e006c36011f85b48b40a809e000828236a01e806488e3691bf8010b7600f1a3817c9660331a9824097e0391ab813898601c,
0x46d00070a98cac6a47530288ed065406f18e0eb464c3bf1970ebc64e3ab19280001422b31c906a835a3421af85d86ca02525a8180b7200a1a482086fa34201b00142e400101c819007a0190b78d9489c03e226821888e09909f0dac6fe0042dd803c69606b25b8054ea605115784300760430bc8cfc7603280bd8c78f76320,
0x478433000002845661ad13e81ac6b434b05800d86c045105304f000413f0b9850437e27d06c0d3011c59b07112e00fa06a01596f404806d01b0e0468249604491f80641701b605d46c417919f81c469637700c16cc03437b00616dc02038b004971c05c34702f92cc066357027130c03814500404ec6b834503992c403c143,
0x400e0a505a027c18c06f18e09fc63e78718e86c46463bb1960f186620a31910eac64a3b31948ebc64e3ad1930000b9c4ae0d70db000413f04304f41a044c04111781820000a204e828435b1a4850006e36b0050df406e5b801296140de4b50300ec06500000508acc35a27d0358d206c40491c782ccb940682cb827c98e0ad,
0x469606a01581b442459a06c09f000c27b00881c414627908589dc1d427508509cc2de49702a05d86ca1431b404ec6b80070a98cac6a414500400ec0867530288d782823530480d2c0d634702f8d140e634307986b00461ab1a78e4c23c2b20dd13285be1a304592c403c1a504612cc0661a704692dc02a1a904792fc0720a0,
0x40003771bc8dfc7161780358d9461a1ae0dd1e1c63a0000528ac86a417515986e4562224157888c35c36c15387d4b6a01b050001c14a0b41548a985562a71568aa013e0c615a8c90f763201d68c981463221d58c9478c331000173895c34f00280e40c803d00c913807c44704c84f800413d1b000dc6d61411af8d206c435a,
0x421623d08382608382b22140ae885c2bd0000ca864831808700246d800b08584d420e0eb08684442120ec20d8ac482a2ac2138ae401000e00282f800614e28b8d8c826364109809821e000003800c64418418b096862025618704dce3e0220bb00042ea0bb0b989542e20ba0b7874491c2d92410b508f82d223d0b442f631e,
0x434e49708292645b806c01581ac6ca17919f8e544e038d1368e044d60710de8e284d837e1348de04ce37613312c03504b60d492e442a4c20d6131435c4cd1708e4c23c2b21a9029000e0a101012b869e09f06305ec63c06f18e0f186620a31910eac64a3c81990f0065e3bf1970ed06543b31948eb464c0002e706bc6da353,
0x464a0002e71d4861c36f007001417c0030a7001c0064131b2043c0005171b1884c04c00038f002061e36e00584342fa1090be041c2f610b19a10c424630f0a7000801c0091b6001415e534190904c6c8213013043c0000070018c643a63250ea8cac1e232d0ec1c7c04417600085d44c617313105c44c216f130121441e491,
0x495c34f04f831835e36d0378c703623231e30cc41463221d58c9478032f1df8cb876832a1d98ca475a32600017382ee37000280e417e03710500f461c3420c286b00461ab0a0152c6864471a8868c27e1a508b069c1e41a908b829000e0a101012b869e09f06306bc6da03b017851401024901086c46463c6198828c6443ab,
0x47141fa1bf07dc6f01f61bb07d0b921fe2de87e0b8c14c2dd052cb680fe2d905246b21dc1a689a85601bb1ab076c6941da1a207646841850bc8cfc35802303884c83561720040db861c36f3a9829421e00038f808834613f0d2845834e0f20d4845c9601a825b06a497221526106b098a1ae1c98478564352052001c142020,
0x405617919f81bc6380001bb8de46fe38b03601c06de0010bc8cfc2de0f0038828c2ea08a0b982b02e2089248869c92e1051c98478564352052001c1420202570d3c13e0c60bb8dc02f631e1e30cc41463221d58c940005ce1c601b46d836c18c874c64a1d519583c490a20f248869c92e10503600ac0d63651c685347022a0,
0x47141fa1bf07dc6f01f61bb07d0b921fe2e30530b7414b2da03f8b641491ac87705601bb1af87746ac1db1a507686881d91a106149601a825b06a49841ac26286b899615d1c98478564352052001c1420202570d3c13e0c60bb8dc02f631e1e30cc41463221d58c9478032f1df8cb87663291d68c980005ce0d68d946ca06a,
0x42ba5ce1a90f1866200005286b46ca2a52e70d480002a71a7850061e36e00485c8e3e00d0d5008c35a3650d78db414800705080803521170d383c834a1160d184fc95c34f04f83183623230518c887563251e30cc40005ce1a900042e60270ba82682e207f0bc897c2de0122418b5891e2da24b028c0e036f0368db071a14d,
0x42e208924b8310b9211c1c908002e613d2480b6c2f631e2e70d480000710bc0e3056636d1b700242e471f0068c382801aa01186b46ca1af0de86a42e21a70b8069421a1a306592b81680a400382840342ab14c0aa43f62ad0fe827c35a1b11918a9c69e3ab192828c6443c019780000e25c82d98db023a2b00dd8d7c3ba4cb,
0x45521fb15687f43623231538d3c75632500006b8b902ae0528dc437a0a40dc9eec6402b21b780000e21af1b80800b9c3521590dbc00039219205d4562224157888c55a30a1558c245523080d706e854e34f15a8c90f763203c38c740002b21b78db861c13700484c8e3e0220bb00042de1d123d01f06ee0182d98db02ea08a,
0x46da1af1b80ac86de0000388e306e20230d4823c34e08d0d2823034608b0d5812035a0f325f80e496e01525980cc96201e25780801400070528dc455e29904f86b43623231dd8cb07663291d78c9c75a3261d58c941463221e00cbc0001ae2e416c868630f1b9008c34e0f20d588ac35a3650d485c434a10d0d1832c95c0b4,
0x46864471a8892404214500400ec05e34209c00f421c75305285e000271f02805dc26e00703805c411217305605d411449706205bc1e04910818e306e217b18f0e4864800003891ec61c36c00280e417e03706e952c6864471a88c3c6e434209c11e80f837700c092404214500400ec05e5b31b600f421c7530b51724238178,
0x49221031c60dc42f631e1c90c9000007123d8dcc6d213f04c84ec19c44606e80d800a0391b6850c6b614500400ec05e34209c0d7c3ae3590eb00f421c7530b5125c1884910818e306e239219200000e247b0bc8dc800413f0c0850449c13d12684ec498463167117459a0001ac0d7828814201c8db400a03905f80dc1ba54b,
0x46de3c8199028c6445ce1a90eac64a39219200000e21771b9008c34e1700d588ac35a3650d485c434a10d0d1832c35e37015587f0b9014d1c60dc45521f215687ccb640181bb01f08f63730d88c8c54e34f1590dbc00007115702946d836e00484c8e3e0220bb00042f23721870db02e20890b982b02ea08a24b83102de0f0,
0x42e60ac0b882242ea08a24b83102de0f0248840c7183710bd8c7872432400001c48c837400584342fa1090be041c2f6431091800801c10b19a001415e32d0ec126442839406c974019009e00382946d85341908abc3fe213013043c0000070018c3c0bc32b078802426471f011125c1880a100d16c803037603e11ec6e62b2,
0x46da35f0eb85140101431ad8d643ac03b0179d4c2d403d08705e00021771b905cc15817104485d411449706205bc1e04910818e306e24641ba06c46463c81990f0065e3b61958ed06543b0194028c6442b21b785ec63c3921920eac64a0000388d806ea3460a0873c27e1830a2802028635b01e8438ea616a0bc00042ee372,
0x41885ce1a906c46462a71a78f186620a31910f206642b21b785ec63c3ab1928e486480000388db40461ab02a86b43181a30c506943121a90c4069c30e4cc06393105bc4ba07192e018a4b405a827800e0a51b60abc5525d01558cb468839416e95a42b049913206bc6e00a100d16c803037603e11ec6e624901080d800a039,
0x46623ab192800014a33f19f81c46da0000bc8db04dc32a0ff86a80462ae1b6069c2e01ad1b286a42e21a5086868c1964cb0ae829000e09f06417441b239510a12604ca3601ba85e00021771b902840342ad0f98aa43e45b200c0dd80f847b1b985bc1e02ab0fe12442065c80a68e306e21af1b805d411417305605c4112497,
0x428635b01e81948c80b23a9821449209c2b402844fe31f3c38c740e236d0bc8db02f631e1590dbc76832a1d80ca072432400001ac06e36104f8d943722b21b79eec6400a519f800035e34f1b700242e471f0068c382801aa01186bc4de1a908b869c1e41a508b06b46ca1a3065932c2ba4ae05a06c46463921920a9c69e3c6,
0x40e236d1dd8cb014a33f0518c887663291d78c9c75a3261df8cb877a32d1d58c9400006b01b8d842ee3491b80d6869809e1a401bc6bc07813e00184f60110bb00044ea0760b880fc4f205713b81b82ea0460b98148b100452420164b0803724000a87000241be0028b780722dc01982de01224b007c4e604f2cd00e028a0aa,
0x48c80b211f8d14ea60851248270ad00a12578080982067261807034608b258807834a08c25980cc34e08d25b805435208f25f80e414000704f8d9465405424b007c21e00038f80882760ef231055c6bc07813e00184f601113b83a84f210b139813c4ea10a2cd00e076832a0d78d3c3623231590dbc72432413f8c7cf0e31d,
0x46da3bb196029467e0a31910ecc6523af1938eb464c3bf1970ef465a3ab1928e4864800003580dc6c21771ad0d5c006355191807464204118b804c630040187812097007d18a0d743540232de80904820b80d68d2c70204509e00086b636b2c4827848a0920a083b427e0861a68d68aa007a226020828a0aa0a18d6c07a065,
0x40823170098c3c09037d01b86a804658503786b46c43491b8104c6c827c003043c00032a02a09ec02227908589dc1d42750851c7c04449600f89cc09e59a01c12bc0404c1033930c0381a304592c403c1a504612cc0661a704692dc02a1a904792fc0720a0003827c6ca3b01940ac86de1af1a786c464627f18f9e1c63a071,
0x46523af1938eb464c3bf1970ef465a3ab1928e4864800003580dc6c234813e8d602d810800588286b010f000042c2ec10d0e0106032e00038f000c62a0080830dc46b020b08c041c13053209110b815c00038f000c62a0081958dc06b020b08c041c13031400b94c824442e05712d004a0021ab80240525b90050c8c03a321,
0x41de37d01b86a804656606111882ae58503786b46c435e03c1668070145055050c6b603d032919016423f1a29d4c10a24904e15a01424af01013040ce4c300e068c1164b100f06941184b3019869c11a4b700a86a411e4bf01c828000e09f1b28ac86de3c21980ed86563b019406bc69e1b11918eec6580a519f828c6443b3,
0x44f81ab18a8d8802c24302e89041f424506a84f86cc5620d0955824c35a04f8d3817a59605996281c038e0248e080f25ca03416f81084c704892ec0e83270500c6c67242b04b84186e224704d8cac6e00090148c5002e4131b212d004a0021ab843c00000703816e401432300e8c840823170098c440d471f0068c3c09013b,
0x465637025a09a028635b3a98214b6a01b2db8040b8e02e18881a896201e00381c0004357190810498206718b804c96e015191807498601c1a1837488e35100480a48263640878000e3e00d187812095e0201e10cc076c32b2e70d482f236c1d58c9477e32e1d98ca477a32d1d68c9875e32700000dc49014401e08f8142348,
0x413e36513e8d604fe31f3c38c740e236d0bc8db056436f1d80ca014a33f0518c8872432400001ac06e3611a406ac6cc01612181744820e6122835427c3672ab04986b42a4123826c69c2a22e501a0acc0c209d8d70b7c08426382446bc11d1ab853068e14a1a283f8976074193828056003d18d8ce48560970d6818020c371,
0x46d80711b685ec63c3b019406bc69e1b11918eec6580a519f828c6443b31948ebc64e3ad1930e4864800003580dc6c23481b100184ea0e813d83ec4f205713b81b82e03372c200dc90002a1be0028b7002525a805c62a3620b7804892c01f139813cb340380a282a807a06523202c847e3453a9821449209c2b40284140007,
0x468249305585c000217502305cc6844800150df00145b801292d40c01ac01186ac6cc27d1ac05bc02449600f85141541431ad80f40ca4640591d4c10a24904e15a01421a304592c403c1a504612cc06637b00616dc0201a704692dc02a37f00216ec01e1a904792fc0720a0003827c6ca1771ad0f086603b41950ac86de179,
0x414000704f8d9476832a1590dbc4fe31f0528cfc1463221e10cc07243240388db4f0e31d0bd8c782f236c00001ac06e3610d68e0c70036605484e86d645e06085041da44c041000006e1440a10d246b635800104ec15213d05311781824500580d6815a34c04713180d04b803e972c0925bd0120e3c14413f0b9850437e381,
0x469808e18c8a3c97007d2c48b5cb7a02411f8d144860d41228248aa007a242096c4f400613b83a42e40010ba84e890c0df0b7804892c01f0bb8d682e20ab24902884fa34b13c83f0b140e0139813cb3403813a83f4b2c0b31c70124b9406826382b46b63581a40d8828635b01e8194ea60851248270ad00a10a282a88c80b2,
0x464211b1888510006355123005862835d121835048a092087800000024811f1544a9855c18b0cace3c31b2b08c6448037207b88300605200cd083c1ec21107c082c31e41d1a9947c1fe52906d842c6ac10719c801001c30f1b7001c56010f000084c04c00018b1c786363190010c406400081b5805848e1e7120864caa81a0,
0x498e0ad1ad8d606903620a18d6c07a0653a9821449209c2b4028428a0aa23202c814000704f8d9478032f1590dbc4fe31f3c38c740e236d0bc8db02f631e1db0cac14a33f0518c887843301de8cb475a3261d98ca472432400001ac06e3610d684ec6e600b083871821a1ca08587242121c8214882085e1540040dac6481ea,
0x471a1a62c3820c4ee0e924884f49040270b900042ea13a13c83f090c0df2c503807040792df02109760f42ae8b2c69e1252a686788b00ee22982e489007e0b7804892c01f139813cb3403811f8d146fe0042dd803c2ee35a2a801e868a07325880786aa0f5260819c4fa34b0b882ac9240a213a83f4b2c0b31c70124b94068,
0x41fe52b0a9109c1b810b1ab001001c30f1b7043c000213013000064471e0030c580040081b30394414030004836841a30f1088c4441e31020d85dc20c00b08683342160cc084825848e2842aa864c48037218c07bcb100451c00d98ac020b1ac0630426026087800098821618d07c0e3e21e1950520b9211c18b82044f4006,
0x4898082121835048a0922a801e86b63581a40d8828635b01e8194ea60851248270ad00a10a282a88c80b21e00cbc56436f13f8c7cf0e31d0388db42f236c0bd8c7876832a1e10cc07663290528cfc1463221df8cb875e3271c90c9000006b01b8d8435a3740728828060106005883c1ec2110c8883432010d08884241d851f,
0x4e3e06919181d497208e189846448c01618a0d74abe12a1a682c0a9e2c012082e08b40a822882988940cf09e000827637313a83f42e20ab2cb02cc9240a21c70124b9406826382b44fa34b1ab813868e05f0b7804892c01f139813cb3403811f8d1496603326180706fe0042dd803c14000704f8d942ee35a09f82182820ed,
0x41240001b08920aa271e1880c58640322003000c01032b1a5802c20e1c608687282161c90848720852208217855001036619207a8ac020b1ac063000635526208586301ef1950520b9211c18b82044f40061c68698b0e08313b83a492213d241009c2e400113c82742ea1142c401149080591c0009021e0002de01f400e2ad,
0x427e0860a083b48980821a40d8861e0480d5008c35a3740d282309660330d4823c97e0390d3823496e0150d1822c96201e257808014000704f8d94b9c3520bc8db056436f1d58c9414a33f0518c8875a3261d98ca477632c0d88c8c35e34f1d78c9c00006b01b8d8448235a1a3891c1f22401ae8c546e023f1a29d4c10a245,
0x414000704f8d9447e3453a9821449209c2b40284b340380bc8db0b9c3520d78d3c3623231df8cb877a32d1dd8cb07663291d78c9c75a3261d58c941463220528cfc72432400001ac06e3611a8047456003d1af8d504fa35009d000868a2be09e82e0a9a2800a282a828635b01e81948c80b201d80bcea60851248270ad00a1,
0x427e18300005102844641ad00f44fa07815884746be0c22b3826c48c0161208d6865634b00480a40043572098d9021e00000381c064601d190810462e01318881a8e3e00d18781203540230d68dd048a0921218350aa007a1a40d8835208f0d3823434a08c0d1822c98601c260819c97e03925b8054966033258807895e020,
0x47903321da0ca81463220528cfc756325000043861e0090d58cd024600200710c068c10b19a001415e32d1a215a42b04641ad050c6d034306e80240524471a885140102490109d4c1c803b0d2001c0064131b2043c000534190884c04c00001b8d80e3c30e1b1002c21a17d08485f020e17b00004382144301a30d182821cf,
0x462020320d870882a23109e829828213600000dc2882470048d1069414222884346e60230d6850834618a0d286243521880d3861c9980c725d038c9700c525a02d435e34f0d88c8c7903321db0cac76832a1d80ca00003600d5027c6ca346085870c86203420e881065805518c01009980c725c031413c007050808095c048,
0x467e39219200000d60371238dcc00413f01f04ec0fc44f0aa912433c552036953028831606d0c4040641b0e0905446010800584346e610b0e1841c46841d1020c603ce14109b04f414c5540d0114016010f0001c7c0d200001b851048e0091a20d2828434d1ba000827e03e09d81f889e1552248678aa406d2a6051062c0da,
0x40724b700a96dc0204b301992c403c4af010028000e09f1b286ac6680081b70c386c410f000001c00671f03485bc02449600f89cc09e59a01c05140102490109d4c1c803b0d20d846a078718e81c46da27f18f85e46d817b18f0ac86de3b41950f206641af1a786c46463bb1960ecc6523af1938eb464c3ab192828c6440a5,
0x43da2410f608fc3d60001240918ad037407489d800c17200089e413a27503b05d42281711a0962008a48402c8e000485bc03e92e411c34d1ba09ec52e27d0f885dc27c32d1a216704264980ad15a42b039406c91906b45d0170050c6d034b0358d140e64cd0a10d0c1e61ac01186a411e1a70468dec0181a5046068c1164bf,
0x47903320000d806861ad1a9001c14202004f831c95c0f3266850835803d13e81e056211d1af8688684019231060488e0990518c8814a33f1d58c947903320bc8db0b9c352000166cea436001e84fc6a035b0a10d6807a2d02328560ad03741238dcc4920210a28020ea60e401d86906c235000001ac06e37500b09143dc243,
0x407a2b10a496cc0340a0003827c1905d11b986b46a434200c911c6d214500404fc6a059a01c05e46d83ab192828c6440a519f8f2066439219200000d67521b000f428413a1bb07c44f803d2ce084c5622aa1ca03642f236c1590dbc00006b3a90d803585d11b9801c14202004f831c95c0f326685081463220528cfc756325,
0x468401922b892489e17e225873088e0ce09d0dd828622a01e00140721a30b7804892c01f01b8dd407602f2b40dd04920210bc8db02f631e0d78d3c3623231590dbc77e32e1de8cb477632c1d98ca475e3271d68c987563250518c8814a33f1e40cc872432400001acea42461b00d4000414112904f44a24630d10d780f027c,
0x400e0032458b6090608323f883864601d190810462e01318881a8e3e00d2c7035cb0c02c2c1035835402313e00f470e03a0d4823c6fe0040d382346f600c0d2823034608b158852498601c260819cb8603c25f80e4b7600f25b8054b6e01025980cc96201e2d9806814000704f8320ba23730d68d486a42ca1a5055868c19f,
0x465c3b31948ebc64e39219200000d67520d60d2c68e3570d580201423691b484fc13213b06700002881422238ddc02c2450f2090c3c62410f1000049024611f152c6860bf2a58d0c88e3510a280204920210001d480723431870dd86b4465032850c4540000a209186c203d1ba00042ee0540ba811c2e60270b880c8656348,
0x46463780050df40545b8012920466e4b500b8c546e032a02a05d800217504d05c4064173013923c18647f107120c10659203b96081ac58601600086cc27c01e8e2c01232300e8dfc0083170098ac429437b006171c05c4c300e16ec01e4b700a96dc02016f009125803e0070019c7c01a2b21b78ec06501791b605ec63c3bf,
0x42f236c0bd8c7878c3311da0ca87603280518c8814a33f1c90c9000006b3a906b06963471ab86ac0103790048e281865c702e12381104c200e85d800217502305bc02449600f85cc0a44800150df00145b803305c407e48402c8e000485bc0390ac86de3bf19705ec63c1791b60ed06543b01940e4864800003586ac13e593,
0x4b0c02c13e00184f60110bb00044ea0760b880fc4f205713b81b82ea0460b98148b1004524201640063552c200dc90002a195018470002418c01006f800a18a005c99412e2de01c89700c52dc01989680b504f001c1423690b7804892c01f139813cb34038003800c21e00038f803456436f1d98ca44fe31f3c38c740e236d,
0x464e3b31948eec6581b119186bc69e0000d606a86f20230d1862834a1890d4862034e18725d038c9700c525a02d435e34f0d88c8c76c32b1da0ca876032800006b035409f19a0cd061c0290040de48263640878000e3e00d00001acea41ac1a58d1c6ae1ab1b480106fc0832dd813490405325b004c62c3661918de0b24077,
0x43543791d80ca056436f0388db42f236c0bd8c7876832a1d98ca477e32e1d58c9477a32d1c90c9000006b3a9091835813a09f090014235719a005848a1b612183244920210001d4848c23e01e090028232301186a411e1a704686941181a304592fc0724b700a92cc0664b100f028000e09f19a029467e0a31910eb464c3af,
0x4b2407713e00f456214c0b7804892c01f109809868c3601a182fc88e3772a58d0c49202101c001407602f01b8dd42161be09e000828232311f8d1428635b01e8dd06c03500a280206fe0042dd803c7160092e380b80120292098d900043571908104982067187812095e020191807498601c0878000e3e00d18b804c96e015,
0x456436f1da0ca81463220528cfc00006b3a9091835813a09f090069e0252dc802896a0171be8d0862a1980b90004a3a18d0bb815041c03019582b84160e5217826042214310683dc20c353290054483815018c010097007d2de80907020452c4827869a34d2aa851448801612181b0aa60441a58da42ea09a0b881fc91e0c3,
0x46e83601a805140100000359d4848c1ac09d04f866803d15887e04fa09e1a68d34b100452aa85147000241220058b7807212181b013c0072a981101423341a58da46ac0de1a30d808b40a809e00082823231a182fc88e3770a18d6ca9634311f8d1449202101c001407a3741b00d4028a00801d80bc06e3750d50de42f236c,
0x400a03d1ba0d806a014500400ec05e0371ba904c6c810f0001c7c01a1aa1bc85e46d817b18f0ac86de3b01940efc65c3bd1968ecc6523ab192828c6440a519f8e486480000359d4848c1ac09f8de80de27c01e961006e2b114e8df00141791b60ac86de0000359d483583482dc8d3c00413d05c05041ce2401a7850c6b603d,
0x410648f0618cac6e058601616480ee0021ab89f007a0090148c5002e38b0048c8c03a3210208ac429637f0020c5c02630f02412d004a5c7017130c0384c103396ec01e4b700a92bc0400a0003827c0cc5b91a78d581283491a6157828c551049091002c34a032090c0ba241073113807c16f009125803e24901088fc68a038,
0x48a60b922f82a46880c022401f807000501d80bc06e375215825c20c00b08482582160cc086833427433409f8de828635b01e8dd06c03500a2802021e00038f80343543791590dbc7843301db0cac2f236c1df8cb877a32d1d98ca475a3261d58c9400006b3a909183582420508dec00217301385d413417103f85dc0a8483,
0x400006b0d58d1420e09f1be03e84800162b104ac48a0d51ad027caac1272cb02cc69c0bd1c70124b140e02e501a07040792638244b7c08419382809760740010d5c4f803d18d8ce4012029191807464204118b804c5620fe18881a861e048261807098206725b8054b6a01b258807895e020124808447e345003800c826364,
0x496006a13a81d82e203f13c815c4ee06e0ba81182e60521880ce4b100452420164b0803724000a80122af18d01d07000241be002862801725d038cb780722dc01989680b50b7804892c01f139813cb34038003800ce3e00d20c08cc4fe31f1590dbcf0e31d0388db475a3260bc8db02f631e1db0cac76832a1d80ca0724324,
0x40fc13a19a04fc6f44131b2043c0000070019c7c01a1aa1bc925803e1431ad80e000a03d1ba0d806a014500400ec05e0371ba8ac86de0711b68f086603b619585e46d83bf1970ef465a3b31948eb464c3ab192828c6440a519f8e486480000359d4848c1ac1be824cb021a513e00186f201423e02f04f60112da841c2ec001,
0x41405900ca92ec0e817702a0d280880021ab89f007a31b19c8cac69000901495480d832300e8e240843210208dfc0083170098ac41fc37900a0c440d430f02409086f64c300e171416c4c103396ec01e4b700a96d40364b100f12bc0400a0003827c6f842b04b84180163540940d1018010d066842c19810904b11601dc448,
0x407602f00000d8ea42461b08d3469e24209f090068001612287a048606c1208648ab62c82a98110a9e1001a9824069606b1a3817c97e03925b80549660331dd8cb07663291d78c9c00024812308f80721ad0508cd01444930558e380921701a005cc04e5ca03405d427838203c920c1064c704892344205be0421618058327,
0x427c34801d80bc49202111f8d140000363a909186c23491a68d3c6b62421a002a48bc12b09d0d342820e72b183e8aaa1931200d0028635b01c001407a3740a2802007602f00000d8ea42461b08d3469e35b12104f86900b9229049c27434d2ab8354aaa1451220058282323124808447e3450a18d6c07000501e8dd028a008,
0x40a831819e043c00071f01105d800216f009125803e17302905d408c4800150c5069417101f92100b238001216f00e437c00516e00cc38e02497282b82b21b78efc65c3c219805e46d83b01940ed065417b18f0e4864827f18f81c46da78718e8f2066400003589182840390d6827c62c13d1a602484880162a80d304820e6,
0x463c3c81990f186623c21980ed86563b41950ec06500a3191029467e39219200000d67521230d3418648e0440e2c0123221b3171c0b800901a130809c59203b90c068c35606f042c37c45a0540cb027c4980ad0e501b25d0064001c00627c00309ec02227703709d40ec58802289cc09e59a01c09e40ae58401b800c6aa32a,
0x404834c0470df001434803017401904ca097131835e5be0d512e81c65bc03912e018a5b803312d016a09e00382846681ac1be8d0c17e4471bb952c686038002850c6b603d1ba08fc68a3601a805bc02449600f89cc09e59a01c00dc6ea03b01785140102490108ac86de3ad1930ecc65227f18f9e1c63a0711b685e46d817b,
0x412c13a00104f4698317029920c10637f00216ec09a4b6035961805834a02204fc0ba14106495480d82421a009f000c10f000001c00632c09f09ec02271f0110c6867a17600089d40ec17101f89e40ae27703705d408c17302912602b448606f962008a48402c961006e4800150e501b235e0a08d6815a38203c8d381e8380,
0x409e59a01c092404271f034891869a2b21b78ecc65227f18f9e1c63a0711b685e46d817b18f0ef465a3ad1930f186623c21980f0065e3b61958ed06543b0194028c6440a519f8e486480000359d4835a03909d8d0c34a47c05e0de402831019c96d420e00901a16001264b003990c068c1060058d106b810d066842c198109,
0x424e58802292100b258401b92000543890210de402835e0a08e3809235a0568e3023834e07a0e0004837c00517141485b5083932825c5ca0ae131835e5c80d692e81c65bc03916e00cc09e003828403c23f1a293001ea4b00398d8059e3540940d101804640c1118c1de45f05491601dc45305c91200fc16f009125803e273,
0x407209f18b8cbc0085bb0268df81064b6035961805834a02215480da4820298c586e455d14395343ca3210438c4417848d10811f434a5900ca960012627c00315403cc27b00895805103141a505d800232a04d89041f432419f0c6823427503b0c6067817101f89e40ae27703705d408c173029159841a562095924034c556,
0x46fc08325b01acb0c02c1a50110aa406d241014c4f800613d80442ec0010b880fc9080590b7804892c01f0b981482ea04624000a84ee06e13a81d8b100451c00090b78072139813cb3403813c815cb080371be0028b700661590dbc76632913f8c7c7603281c90c9076832a0388db4f0e31d0bd8c782f236c00001ac48e1ad,
0x40145d006417282b85bc03916e00cc16f009125803e273027966807000700190c069810f0001c7c0d22b21b78efc65c27f18f9e1c63a0711b685e46d817b18f0f206643c21980ed06543b01940e48648000035891c35a03904f8d1868c10b0e5800021c4301a6000828224409e890c00014409f04e828444f19f0010b7604d,
0x464a0a3191029467e0000359d4835a13e01c8cbc0125c702e0e281864c202716480ee35604a15780ea48e0440c886cc00901a0c5c65e0031aa89f000c32c09f0ca80a827b0088c5069417600089d40ec31819e05c407e27902b89dc0dc17502305cc0a44980ad162008a48402c961006e4800150e501b238e0248e0004837c,
0x415e32d0e800243781421ad11940ca3601a90d086781450040000ea400629a90c435a03d1a18ddc88c0190a18da028a0080001d4800c03d1a10cf014e140001115c16213d1b0050c6d03530480d1c0be34307992fc0724b301992bc0400a0003827c68c13b1a180dc6ea145004001c00671f034891869a3bb1960ebc64e3ab,
0x414213f1a30d3cb700251a48d8496a01701d80bc3543790d68cf076032800001acea403c05084e827835218a0cbc0d634a03212dc02a44e01f028000e13e197827c68c03800280f46860371ba80ec05e00700194d064221301310c069810f0001c7c0d22461a68ecc6520a3191029467e0000359d4835a33c007000c246005,
0x419e13b03f115c49444e01f112c39a4491208c440d44b100f0dfc0085bb007956c3d231f0c592fc0720021b30c8c03a4c300e002405230f02412bc0404131b2043c0000070019c7c0d22461a68c5c0264b700a86a86f21ad19e05e46d82b21b78f086603b61958ecc6523ab1928efc65c3bb1960eb464c0000359d4807203c,
0x448c34d0d50de48a617f13e00f45621f91a902c48ac0a72e180f035a33c1590dbc76c32b0bc8db077632c00001acea4039050850463432f05585c067a49205112181be38e0248e080f25ca03416f81084c704892ec0e83270500c6c67242b04b84186e231419785cc04e483041961805827c01e8ac42963531648d280c813d,
0x4b8603c18881a896201e1c58024b8e02e0010d9864601d2618070012029187812095e0202098d9021e000003800ce3e0691230d3462e01325b80543543790d68cf056436f1d80ca02f236c1d98ca47563251df8cb875a3261dd8cb072432400001acea403905085046940e02c582f47040791a7849cb7c0842ab8468976074,
0x469a45f06809f007a2b10a50d186c00371ba8d0c6ec30f02412bc0401aa1bc96dc0201ad19e0ac86de3c219805e46d83af1938eac64a0000359d480720a109e8c9865e00a1be80a8b700252408cdc96a01718a8dc420e33918d0cbc2e207f247830cb2407713e00f45621f91ab03786a40b122d06008ac0a70b7804892c01f,
0x403e0371ba96dc02038b004971c05c3431bb00086cc32300e930c0380090148c3c0904af010104c6c810f000001c00671f034891869a31700992dc02a1aa1bc86b46782b21b78ec06501791b60ecc6523ab1928efc65c3af1938e486480000359d480720a109e8d3c16659704f8e3809235b09597280d05630a3931c122246,
0x44260262098d9021e00038f81a448c34d0d50de435a33c1da0ca856436f0388db42f236c1d80ca077e32e1d98ca475e3271d68c987563251c90c9000006b3a900e414232f0050df40545b8012920466e4b500b8c546e210704b90a814032619785c40fe48f06196480ee27c01e8ac429435606f0d186c045a05405bc024496,
0x4b70025105846020e09825a805ca6412221702b862a370195026cacc20d1af01e04f803d15883f86880c023183bc89007e09d000827a34f09f8d1807a0190a18da000436600480a46863762238d4464601d18b804c6f600c187812028234a261807096e0152db8040b6a01b2578080b340380b7804892c01f0a2802000e003,
0x40ec5880228e000485bc03909cc09e59a01c09e40ae58401b8df00145b8033027800e0a119789fc63e2b21b78ec06500a519f828c6443921920ed06540711b69e1c63a17b18f05e46d80000359d480723231a300c041e0b7108850c41a0f70850d4ca4015120e054063004025c01f4b7a0241c08d042e033724000a86f800a,
0x400071f034891869a1aa1bc86b46782b21b78ecc65227f18f9e1c63a0711b685e46d817b18f0f206643c61988ed06543b0194028c6440a519f8e486480000359d4807234a03b8d581285931bc15780ea2461a686a86f21ad19e09f000c27b00885d800217302905bc02449600f85c407e48402c85d408c48001509dc0dc275,
0x40da4820298c586cc3231a309f000c27b00885d800227503b05c407e27902b89dc0dc17502305cc0a400901a162008a48402c800c6aa58401b920005432c02a8ca80c23800120c6008037c0050c5002e4cc063932825c5bc03912e018a5b803312d016a09e003828465e16f009125803e273027966807000700190c069810f,
0x477e32e1dd8cb07663291d78c9c75a3260518c8814a33f00001acea43460c184f869c24504911940ca23f1a295403cc3601b98cb00aa31400b97401904cc06392d016a145004091869a1aa1bc86b467803c00280e469403b01780dc6ea3c81990ec06500000359d4813e32f0418dfc00858601616ec09a34a02212d8026552,
0x46ac2cc1a5055868c19f22d892c89e24522589082840020a088a427e22809e8c3027622712287a048606c120864847e27f2ad87a4aa62832a78a08a9a1e5191807463e18b18b804c62618618881a898601c25f80e496e01525980cc96201e050001c13e32f01e001407234a0d50de435a33c1230d3428a00801d80bc06e375,
0x456436f1d58c942f631e0bc8db077632c1d78c9c75a3261d98ca44fe31f0388db4f0e31d1df8cb877a32d000028448c13e1b0890463802b0388db40de31c0358d3800006c1a30d18ea632f00001ac69c0213a98cbc0002491a68020ea632f000051469402f3a98cbc00003b19e0de435600d0d68144e3c0a50001d4c65e369,
0x407a0191a182004f800613d80444ee0282c380b44ea0622c181284e60562c081604f20632c78168afe07b2238d4461e05e0bb00042e602724180ec6fe0042dd803c2de03123e80d46f20142da806c2e203223f80d86f600c2db80402ea047245812c70e03a2e180f08f60711bb8060b6601a1c90c900d83460a28d28ea632f,
0x464817b18f05e46d83bb1960ebc64e3ad1930ecc6527531978eac64a27f18f81c46da78718e8ef465a3bf19700001421ad09f00dc2803151a381e0b341061af8d7092e05409d000865634709e82e02820e718882f062e053190821c91a05b1c48108b8a0b6191822091e04c1c58024b8e02e1a2824c286368003800ce3e022,
0x40e21431b40d0c10027c00309ec022277014161c05a275031160c09427302b16040b0279031963c0b457f03d8ddc0305b300d001c00671f01105d8002173013920c07637f00216ec01e16f01891f406a37900a16d403617101911fc06c37b00616dc020175023922c09638701d170c0782b21b78ed065406c1a30514694392,
0x469034e01216f00fa38108112e411c58904f0d3416045105312143a413c0010c642a213b1ae14841ee35e03c083006059a08308443be20f0c6882c1ca49702a14703301061b88cac6e021301300086ae323044123c09838b004971c05c3170298c8410e48d02d8e240845c505b0d14126009014904c6c810f0000c3c0bc47b,
0x42ec0010b9809c90603b0b780c48fa0350b880c88fe0360ba811c91604b13b80a0b0e02d1bf8010b7600f13a8188b0604a1bd8030b6e0101398158b020581bc8050b6a01b13c818cb1e05a1c380e8b8603c1590dbc0d83461d80ca04fe31f1dd8cb075a3261d78c9c7663290388db4f0e31d0bd8c782f236c000028435a480,
0x46f20142da806c2e203223f80d86f600c2db80402ea047245812c70e03a2e180f08f60711bb8060b6601a1248d342f236c3a98cbc07633c0a28d280d83461590dbc7563250bd8c7877632c1d78c9c75a3261d98ca44fe31f0388db4f0e31d000028435a24609f08f869e00a1be8404b700252c281bc96a06013e00184f6011,
0x463e0711b69e1c63a00005086b448c13e18e0d7448a0922a801e869034e2408cdc62a3470a08c8c48231c1b00d8806c00501c8cd0e3e02201e806468608013e00184f601113b80a0b0e02d13a8188b0604a1398158b0205813c818cb1e05a2bf81ec88e35118781782ec0010b9809c90603b1bf8010b7600f0b780c48fa035,
0x409427302b16040b0279031963c0b457f03d911c6a230f02f05d8002173013920c07637f00216ec01e16f01891f406a37900a16d403617101911fc06c37b00616dc020175023922c09638701d170c07847b0388ddc0305b300d051469475319781b068c2b21b78eac64a17b18f05e46d83bb1960ebc64e3ad1930ecc65227f,
0x40e237700c16cc03406c1a30ac86de3b619580ec6782491a69d4c65e1451a50eac64a17b18f05e46d83bb1960ebc64e3ad1930ecc65227f18f81c46da78718e8ef465a3bf19700001421ad1230cd000413b11005042dc13d0b688f869e1431b4001c00671f01100f403234304009f000c27b00889dc05058701689d40c4583,
0x40845c505b0d2c058009014904c6c810f0001c7c04403d00c8d0c10027c00309ec022277014161c05a275031160c09427302b16040b0279031963c0b457f03d911c6a230f02f05d8002173013920c07637f00216ec01e16f01891f406a37900a16d403617101911fc06c37b00616dc020175023922c09638701d170c07847b,
0x463e0711b69e1c63a3bd1968efc65c00005086b427e31c0ea0c6c67248609604186e238203c8c502725be042120069c4bb07a162c17a3490410d3c24c55706a80d800a24400b00e40c824302e89041cc23f0da913807c44d04304f863831105e001c0060021ab8c8c11048f0260e2c0125c70170c5c0a632104392340b6389,
0x40b0279031963c0b457f03d911c6a230f02f05d8002173013920c07637f00216ec01e16f01891f406a37900a16d403617101911fc06c37b00616dc020175023922c09638701d170c07847b0388ddc0305b300d091866839219201b068c03b19e05146942b21b78eac64a17b18f05e46d83bb1960ebc64e3ad1930ecc65227f,
0x435a03718a8d3c0f035f061166820c56704d925c0a832b1b80c502724801a70d2410403600280e40c844e01f113410c0021ab8c8c11048f0260e2c0125c70170c5c0a632104392340b6389021171416c34b01600240524131b2043c00071f01100f403234304009f000c27b00889dc05058701689d40c458302509cc0ac581,
0x42e602724180ec6fe0042dd803c2de03123e80d46f20142da806c2e203223f80d86f600c2db80402ea047245812c70e03a2e180f08f60711bb8060b6601a09f8c707243240360d1807633c3a98cbc28a34a1590dbc7563250bd8c782f236c1dd8cb075e3271d68c9876632913f8c7c0e236d3c38c7477a32d1df8cb80000a1,
0x40000a10d680dc68e0782cd04186be36a24b81502803471958dc0004357191822091e04c1c58024b8e02e18b814c642087246816c7120422e282d86a60d700480a48263640878000e3e02201e806468608013e00184f601113b80a0b0e02d13a8188b0604a1398158b0205813c818cb1e05a2bf81ec88e35118781782ec001,
0x407847b0388ddc0305b300d051469403b19e01b068c2b21b78eac64a17b18f05e46d83bb1960ebc64e3ad1930ecc65227f18f81c46da78718e9d4c65e00005086b466834e1a481e89023372a883e462a34f0b780c48fa0351bc8050b6a01b0b880c88fe0361bd8030b6e0101230cd02f236c0360d1856436f1d78c9c75a326,
0x468e13f18e0d1412634706b0d4c1ae1431b4001c00671f01100f403234304009f000c27b00889dc05058701689d40c458302509cc0ac58102c09e40c658f02d15fc0f64471a88c3c0bc17600085cc04e48301d8dfc0085bb00785bc06247d01a8de40285b500d85c406447f01b0dec0185b700805d408e48b0258e1c0745c3,
0x42de03123e80d46f20142da806c2e203223f80d86f600c2db80402ea047245812c70e03a2e180f08f60711bb8060b6601a0a28d2807633c0360d1856436f1d58c942f631e0bc8db077632c1d78c9c75a3261d98ca44fe31f0388db4f0e31d3a98cbc0000a101b0c7000414105384ec0fc457058912418003800284f46c0037,
0x4ea632f000028427a3141a380082820a709f80f827607e22b82c489e064224830007000509e8d8068a0931a3835869602c1a9835c286368003800ce3e02201e806468608013e00184f601113b80a0b0e02d13a8188b0604a1398158b0205813c818cb1e05a2bf81ec88e35118781782ec0010b9809c90603b1bf8010b7600f,
0x42e203223f80d82ea047245812c4ee0282c380b46fe0042dd803c4ea0622c181286f600c2db80404e60562c081606f20142da806c4f20632c7816870e03a2e180f0b2612d1c58024b8e02e0360d1856436f1d80ca049234d0bc8db077e32e13f8c7c77632c1d68c9875e3271d98ca40e236d3c38c742f631e0a28d28756325,
0x465c27f18f81c46da78718e800014213d1a70404b0a06f1be002869207a2dc0094aa235d2408cdc96a0170d50de435a33411f8d146c036238f80884820b801e80646860802bf81ec88e35118781788f60711bb8060b6601a1228518abe12a22d02a006c31c1ab81dc4f800613d80442ec0010b9809c90603b0b780c48fa035,
0x40524131b2043c00071f0110c3c0bc17600085cc04e48301d8dfc0085bb00785bc06247d01a8de40285b500d85c406447f01b0dec0185b700805d408e48b0258e1c0745c301e11ec0e237700c16cc0341aa1bc86b466803618e0ac86de06c1a30f086603ab19285ec63c1791b60eec6583af1938eb464c3b31948ef465a3bf,
0x477a32d1df8cb84fe31f0388db4f0e31d00002846563470248e3c2085ca034124c4bc4c70488c9c14042b04b84186e23141a3965c13e35b060917c1a027c00309ec022277014161c05a275031160c09427302b16040b0279031963c0b40021ab8c8c11048f0260e2c0125c70170c5c0a632104392340b6389021171416c009,
0x482636408780003543790d68cd06c036201b0c7061e05e23d81c46ee0182d98068e3e0220bb00042e602724180ec6fe0042dd803c2de03123e80d46f20142da806c2e203223f80d86f600c2db80402ea047245812c70e03a2e180f00d83461590dbc7603280bc8db049234d0bd8c7877632c1d78c9c75a3261d98ca4756325,
0x463c1451a50eac64a3921921d4c65e03b19e00001423141a584046f800a2c281bcb700251a481e890233725a805caa234b18a8dc06220bc003800c4f800613d80444ee0282c380b44ea0622c181284e60562c081604f20632c78168004357191822091e04c1c58024b8e02e18b814c642087246816c7120422e282d8012029,
0x463827c00309ec02217600085cc04e48301d85bc06247d01a85c406447f01b05d408e48b02589dc0505870168dfc0085bb00789d40c45830250dec0185b700809cc0ac58102c0de40285b500d89e40c658f02d0e1c0745c301e0ac86de06c1a30ec06501791b609fc63e3bb1960eb464c3af1938ecc6520711b69e1c63a17b,
0x465c3bd1968eec6583b31948ebc64e3ad1930eac64a0000508cdc01437d08096e004a48119b92d402e1aa1bc86b46685850378d2410444d04304f80041411b50d4c1ae03d00c911c6a230f02f11ec0e21431b4001c00671f01104ec6b835e03c166820c49702a0cac68e3450498d0c10057f03d8ddc0305b300d04f469c036,
0x409848d02d963c0b448b025961c05a48301d960c09447f01b16040b047d01a95fc0f647b0388e2c0123890210e1c07437f0020dec01837900a0ddc0305c7017171416c5c301e16ec01e5b700816d40365b300d0ac86de06c1a30ed86561791b6092469a753197851469403b19e0e4864827f18f9e1c63a0711b685ec63c3bf,
0x418435e03c166820c49702a0cac68e13d1a708fc68a3601b100d86381aa1bc86b466803d00c850c6d00090148d4c1ae3450498d0c1004131b200086ae4471a889f000c10f000001c0063230440c8410e3170298c4417830f02f09ec02271f01105d800227903185d408e27701405cc04e27503105c406427302b05bc06248f,
0x40e43b419502786380002de0ca018a3b4195027863800025c0c940cc3b019402786380002dc0c9016a3b0194027863800025a0c8800e0a519f828c6440a119b800013c31c03c8e0c2585be042121c67a4bb03a0c6c6721061b88c5069658b05e8d3c24c55706a891002c24302e89041cc13e001091c1361411b504ec6b8566,
0x46de5ca19b800071c33403c8ac86de5be19a00007043280120ac86de5bc19400007003240050ac86de5b819200006f83320638f2066409e18e00009983310970f1866209e18e00009943300ae0f0866009e18e0000b943370d78f0866009e18e000098c32b0d50ed865609e18e0000b7c3340718ed865609e18e000097432a,
0x40120342180d306580550018d5463004018a005c21e000195018400e00338f803499433025a0c889703252660cc40001ab0bb8cfc0085bb0268df80764b600992080a62b21b78ecc65209e18e01b068c0000d585dc62e33d0210e200b65c5052123010e4c00208ac86de06c1a30ef465a09e18e00003561771908cdc0922b2,
0x42de03719e8d4c83819a08586cca420f700200380120342180d306580550018d5463004018a005c21e000195018400e00338f803499433025a0c889703252660cc40001ab083083466e03010686c441e0f6084002ca3e0ff0858d5841618f08385e462e33d10883e021a17a294836c84a1211908cdc4260261878db800800e,
0x491813b00480d086034c196015400635518c01006280170878000e3e00d19501844ea0fd2cb04109260d313984c44f20fc2c504b090e0d11248d34ea632f0a28d284fe31f0360d187043280388db4f0e31d1c70cd056436f04f0c707663292650cc096832225c0c949983311de8cb497432a1d68c9875e3271df8cb80001ab,
0x468e0d62c181286f600c2db8420964186189053c82c134084002c2160b710700c041a3371058778a3220210883e0a520db109809821a17a212848420e339002003800e00313e00184f608113b80a0b0e02d1bf8010b7604d25b004c62c36b18881a89621072da00506f003523e00c463407419081049820a42e2010871005b,
0x463634f1a504f807a34b00280e40c803d0cf913807c44b0e680ec6780001a50d1806c13f1a381b448c0162a9855448605d22700f827c36712083e82760b9122835407a0190a18da047e3452b106848a41252ab04986860dd1b00d8888e3511878db869c0bd1ad027c69602c1ab81dcb2612d1c58024b8e05c2610074644349,
0x40120342180d306580550018d5463004018a005c21e000195018400e00338f803428a34a3a98cbc07633c0360d1856436f1d78c9c13c31c1df8cb84fe31f1d98ca477a32d1d68c9871c3341c10ca0f0e31d0388db499433025a0c889703252660cc497432a00006ac2de34e19f04ec2fc14312411382ac4531638514694000,
0x469602c1ad027c69c0bd13e00184f608113b80a0b0e02d1bf8010b7604d10883e021a17a25b004c4161de294836c84a12118b0daca322020838ce464204118881a89820a4258841c4ea0fd2e201084f20fc2da0050b2c1041c4016cb1412c1bc00d44e6131249834c91813b24383448f803118d01d04260261878db800800e,
0x46624ca19812d06444b81928efc65c27f18f8e0064878718e81c46da0000d585c406c13e1a300f067a09612384642743672a7840068637601c001428635b01e8d2c27e34701b8cf468e0d62c181286f600c1ab81dcb6e1082c984b49641861c5802462414f2e3817082c134261007421000b1910d242160b710700c041a337,
0x401c34b01609f000c27b04089dc05027507409cc21227904e962020448501f961c05a37f00216ec09a4b60098c586cc32300e930c0b85c60048e2809848e03f800c6aa3180200c5002e32a030801c00600901a10c069810f0001c7c01a32c02a8ac86de3bd196827863806c1a305146942491a69d4c65e03b19e0ecc6524cc,
0x40001ab0b880d827c33e19f04ec2fc14312811382ac45f10605146940001938d6c69413e01e8d2c0845c50520e204224c0020964032a3201a48d5025210b066157050c13a001091002c14119188fc68a247036890c0d82410c904f46c03600d1954c08854f0800d0c6ec038002850c6b65681a20c3c6dc10d088909c1b8004,
0x464601d2618170b8c0091c5013091c07f0018d5463004018a005c654061003800c0120342180d3021e00038f803465805513a83a04e610913c8274b1010224280fc28a34a1248d34ea632f01d8cf07003240360d184fe31f3c38c740e236d1590dbc13c31c1d98ca49983312650cc096832225c0c9477e32e1c70cd098c32b,
0x49703251df8cb80001ab0b880d867a2c12258730a9e28109d00084880160a08c8c27a2471208a148a62c52ab8b1869e34811f8d1448e06d12181b06c01a32a9811068c33d01c001428635b01e8d2c64c0912b40d106b409f2cb04109260ab1a580b069809e13e00184f608113b80a0b0e02d1bf8010b7604d25b004c62c366,
0x44f608113b80a0b0e02d1bf8010b7604d25b004c62c366191807498605c2e3002471404c24701fc00635518c0100628017195018400e00300480d086034c0878000e3e00d19601544ea0e813984244f209d2c4040890a03f01d8cf07003240360d184fe31f3c38c740e236d1590dbc13c31c1d98ca49983312650cc0968322,
0x40060031aa8c6008031400b8ca80c24471a88c3c6dc00901a10c069810f0000cb00aa71f006892469a753197851469427f18f81b068c2b21b78ecc65209e18e0efc65c38e19a0e0064878718e81c46da4cc19893286604b419112e064a0000d585c467c00501e8b10072064228091889c03e09f0cf869602c1a602784f8006,
0x40042450a2850426c24107d04f41a013b05480f40321431b408fc68a5540d011401605620d0917818234306e8d806c403619e8d3013c34b0160d6813e27c00309ec102277014161c05a37f00216ec09a4b60098c586cc32300e930c0b85c600489e413a5960820e2809858808109d41d0273084924c15648e03f921407e007,
0x497e1ab2e30024b880422e100e871404c1c4016c70c04b247026891813c245011c42602600200380120342180d306580550018d5463004018a005c21e000195018400e00338f803477e32e04f0c7077a32d1dd8cb056436f0360d1899433025a0c889703252660cc40001ab0ba8cf40da24600b154c2aa24302e913807c13e,
0x46dc00901a10c069832c02a800c6aa3180200c5002e10f0001c7c01a32a03093286604b419112e064a4cc19882786383b31948ac86de37c19901c46da17b18f05e46d84ba19500003562111a202dc41c0300850d2441a190105863c21a23b1088780a56152294836c8462b7293881864601d190810463e18b26181709820a4,
0x4a5e1e1193024400800e00480d086034c196015400635518c01006280170878000654061003800ce3e00d2650cc096832225c0c949983312630cac0001ab1068d243881061a9907856641c0cd148c31c5210a18c680e8004007001c00610b1ab0c5c0264b702696e800837e1a105c800217519e85dc67e16f1a705c467c30f,
0x4a3e0ff0858d5862e01325b8134b740041bf0d082e40010ba8cf42e233e0b78d382ee33f002003861e36e00480d086034c0018d54426026087800000e003196015465406118c010062801738f803476632904f0c7056436f0388db46f83320bc8db02f631e2660cc499433025c0c9496832200006ac66e0972150af020c337,
0x46560ad2630cac35833d0000d686540f425d0ca835833d0000d3864a08e25c0c9435833d0000d3064406025a0c8835833d0000d2064010c3dd8c8035833d0000abc67e3453a98cbc6c033100008fc67c3790d58cdc0001ac19e8d9413c31c0d58cdc000360198802c20e0e508686d021216c10500c041a3491088d1041e0f6,
0x44ee0e913a86e04e61b7240814807000501b8d6028635b13f8c7c0d83461590dbc77e32e04f0c7035833d1b00cc46b432a1a70c946983223a98cbc7663291be0cc80e236d3c38c7407633c1a40c8028a34a00000f06461731a2002c20e0e508686d02161b208485b021e0000001c7801020b19805049943300d60cf400035e,
0x400671f04a86b067a3bf19702786381ab19b8abc67e2b21b781b068c1791b605ec63c75319780ec678348190051469435a19500004243230b805b84f41761a280184fa07713d8a50b2612d1c58024b8e05c26101386ac0942af01d448c34812181b027e03e2a9811089e0641a581ac96e04d13c815cb740042c204046fc342,
0x407000501b8d6028635b3a98cbc28a34a1a40c806b432a1a70c946c03311a60c8835833d1de8cb413c31c1dd8cb075e3271590dbc0d834601d8cf000003c1a10c4c63e3210bb8d2412835702715780ea4c302e09181945c60048e2809848e04d05d000203800280dc6b01431ad85cc68803d1a190c069810f00014d0642007,
0x469810f00014d06420070019c7c12a1451a51d4c65e3481900d6865434e1928d8066234c19106b067a00010904244222461a5817427c0021210d002760ee12384648b21280a08d7ca9e10009e8d806aa0f51a9824068e05f260829097e1ab2598420b880422e100e8b6c00c1c4016c70c04b1bd00d891808724509708fc257,
0x462414f20b04d02e6344191037084c0ec01e8d0c86034c0878000a68321003800ce3e0950388db47003240bc8db02f631e0360d1856436f1de8cb413c31c1d78c9c77e32e0d60cf4ea632f01d8cf06903200a28d286b432a00000144241091088d3400413d18984fc0ba141064890868013b04b00dc6b01431ad80f4686430,
0x4f0e31d00005d84f427613c1c782de27c1a48d042e00010b784ec2ea09a246816c91e04c1c481086f600c1c58024b8a0a42db8420b8e05c26003d496405f26101386a81291a304006ac0942ae046ca9c1192af01d448c34b0bb8d246400db18f0818a500f8293078068637601c001406e3580a18d6c61e0be2098d90a2e363,
0x4a9c1192af01d4aa406d01c001406e3580a18d6c2e634401e8d0c86034c0878000a68321003800ce3e0950bc8db02f631e0388db47003240360d1856436f1d78c9c13c31c1df8cb87663290d60cf4ea632f01d8cf06903200a28d286b432a000084862632318b891c6961311390d643563373a98cbc55e33f0bc8db00e236d,
0x421e00019602bca6832138f825428a34a3a98cbc6903201ad0ca869c3251b00cc46983220d60cf4000005109042469c3490b700044f22930ba82684fa02c13d82044ee0280bb814c2e23412c984b491e04c2c380b490603b1bd80307160091bf8010b6e1082e38170b7604d259017c98404e25b01ac68c1001ab0250694044,
0x46903201ad0ca869c3251b00cc46983220d60cf4000212085891869a0301088bd041e21f1068bcc41633038f8254000212004043469600209e8c4827e05d0a0832448434009d825848e34b18b03fca3c0f610700c042234d191037062414f10686c484c0ec20b04d006e3580a18d6c07a343003800c41633000480d086034c,
0x407a343003800c41633000480d086034c08780006580af29a0c84e3e0950360d1856436f1de8cb413c31c1df8cb87663290d60cf4ea632f01d8cf06903200a28d286b432a000001442410b1a7800827e05d0a0832427a1be09d833048434001b8d6028635b01e8d0c86034c0878000a68321003800ce3e0950a28d28ea632f,
0x400003c01b00e06a03450b784ec2e207f13d82042ee053246816c91e04c2c380b490603b1c481087160091bf8010b8a0a42e38170b7604d26003d498404e25b01ac6a81291ab02506940442ae046cabc0752a901b448c34d19105486400db2950644a500f810800c062c19910782dc41a1b320d04d407000501b8d6028635b,
0x409c1ac19e80009843571ac83d435833d00013006aa35704806b067a00025f0d4c6ac06b0d60cf40004b61a58d540be1ac19e80009643471a981cc35833d00012c068a31f00309fc63e00013c09e84e827613909f063c0010bd8c782f236c00005d02e41760b705c06a40020a28d2800013e0a0050827413c1a8801407633c,
0x40d8346000160c6f436a02c01b068c0002c08de06d20350360d1800037823e8da025635a195000007256222f0d9c24e34e19280000725562290d980122b21b78000b8c38b1b2810856436f000171071236201d0ac86de0002e10e1c6c20041590dbc0005ba1bf8d7c0182b21b78000b6c37b1ae805056436f00016d06f235a,
0x468c38e19a0000b2c4921bc81300d83460000e2891e37810881b068c0002c88e206ee05b0360d180003882468dd40b406c1a30000b1e38619404b00d83461c10ca000058a2430dcc20438019201b068c0002c412106e42d50360d180004821bf96186e002d0360d180005871bf0dbc20237c19901b068c0002c212006d604a,
0x419275319780004861411a3039cea632f000090428232e02e9d4c65e00001e04fc48631c02e02786383bf1970000b8e4c3196829013c31c1de8cb40004c12e28cb035609e18e0eec6580002e192fc65204d04f0c7076632900016ec96e32708402786383af19380009665b7193041c13c31c1d68c980004b12da8cd020806c,
0x45f60711b69e1c63a00013c85d47062fa3c38c740002770ba8e085f278718e80004ea1751c08be0f0e31d00009cc2ea38007481c46da78718e80004ee1731bf86e0f0e31d00009d42e637e0db9e1c63a00013985cc6fa0e80388db4f0e31d00009d42e237c0849e1c63a00013985c46f61310388db4f0e31d00009cc2de37a,
0x400027c0b8891c27a2771c484cc2f236c3a98cbc00016f09e89f067e3150bc8db0ea632f00009f02de24709d89dc66e0ca1578cfc3563370001c7848c1420bb09e863a0110388db4f0e31d00005dc4f63880859e1c63a00013c85dc70e0ea3c38c740002770bb8e1821478718e80004ea1771c285bcf0e31d00009cc2ee384,
0x4ea632f00009ec0722470a085d44f839018c05e46d875319780002e627c0a08e3c37e1791b61d4c65e0000b889f028238e0ba05e46d875319780002de14113e0e3462e1791b61d4c65e0000b980e427e24713e09ec7181730bc8db0ea632f00005c44f813f1c5843c2f236c3a98cbc00016f09f89f07143160bc8db0ea632f,
0x468634a1ba0514694360198800007a2461aa0d606903200a28d286b432a00000dc28432b1ae0d786560001a104ec68833c1af0d2064003b19e00000783520a08d086a835e19580ec67800001e04ec6883411ad9d4c65e00001e050c6643421be0cc80e236d0000df82e63241a08e006480711b680006f41711b60c642f236c,
0x4000534190801c00671f04a80004242470b705d84f43231910d0cea632f0d60cf400000629a90c407a3201a01d4c65e34c1910d8066234e1928d68654348190000006c2421230cf86907531978d3064434e1928d68654360198800006c24609f09086463233a98cbc47e33e00009180782400a08d606ec753197800061c039,
0x425234415f957023654c0a200e06a0037195850c66403d190001c00620b1980c4023e4140758c802424240bc841801610b1a7842469c10d1a580240684301a60cb015e534190843c00071f04a800000a2121238c946ca5c71968e286f04c21ac92380fe35604a05c068a55e03a80e06a0037195850c66403d19010c069810f,
0x42840391a10c4448c13e0bb0ca86f827418f05c06a427701405cc6485871b78dfc6be5bb19392d86aa34a02215480da31607f94781ec20e018084432220d0c814ac2a432319109e452217509e09ec32827d04989cc0ac17705e05bc0625911bb92346ea5811b491f46d03891b10de46b45c519616d46684c01ab92c063e354,
0x40065171b194d064271f04a800000a21219782682e83522478de02e236c1c58d946f635d2e38cb4b6e3262610d649643531ab03782de33f1a30d808b40a809e0d4427633c1a28c7c9623342da0d686f03692c006504f431d0a08d182e632413e80b0b0e36f1bf8d7cb7632725b0d546940442a901b048433e01b8cac00071e,
0x40a071e013145c4ea212197800000a32518f09ec7102791c389d470a2731c205d865427d01609dc0505871b78dfc6be5bb19392d86aa34a02204fc638552036090867c2471928c4023e414075841801610b1a784346961091a70d0c6940381a800dc65614319900f464000901a0c3c17c4301a6104c6c832c057843c000007,
0x467c03d1aa00dc6563220ce89ec43c177011091c0d214317780180a000038f8cc06a41751c005c46f616f1bd05dc0441731a20c8833a00602800f46a82470348000e3e273197834c2dc3522490de42ea3810b88df0b2e0fd0bb80882e6344191067400c05001e8d5048e0690001c7c4ea32a05f104c45e30e03804385d2006,
0x467a43019e000007a321190884c66200029a0cf469810f197800086033c0131c7c6600001098cc400071f198000021e32f0019c7c6600000038ca86a416f06885c407e4861b992106e41751c1962c1f858904e89e063c27319789d465427d01609dc0505871b78dfc6be5bb19392d86aa34a02215480d80381a805cc688242,
0x420c0091a18c784ee37f13a8df84e637d00009e04f427c0b98d0063c2771c109d47022731c000004f027a13e05d467a3520b783442e203f0b9814890c3732420dc890036b0ba8e0cb160fc2c48274b0a05700005d84f233c1a800f4642037199000007032b195850c64000001b8cc866403d1908000286320190001c654534,
0x420e3361058ccc64c14718d0468ac43672ab0d988be0a922982e427435109e8e244ec31e09f8e2c28238e13a8df04e637b0b80d486463221230c742ea33d0b98d004f233c1098cc4e3e3300878cbc00a3250038ca807032b0a18c8000017613d09f02dc345005843438e10b0bc042446e42b104907c33810f1978000636327,
0x465258e06b92f86ac00013e8d4c66e35f1bf0dbcb763272c300b096c35500009f46963351ae8de86d45b719316081ac4b21a980004fa34718e8d4427633709f8e2828238d09e8cfc4ec3490b70d144f233c1230c7428632038f8cc000017613d09f064403010782dc41a1e110886382143352970aeca4419b0010038012343,
0x407032b13e8ca00001760ba04f8aae5630b70c4064037f194867083c1780040db821433a1870cec00e32a38f8cc000031b1900c4064e3161910c746b43781b496d466858004992c063e3441a084e86a21411a10d4c66e13f1a38d2c66a13d067912c24834718e80f464214319000dc66403819580004fa3281b08e186505c3,
0x40001760a005d027813e18e836801033920d85dc20c00b08683342120960858d3448e0751910c7400e32a38f8cc021e32f0a18c8042633100004ec62032018b0c9cabc31b19a8c746463440b90d482e22592410dc0b0e28e18b81b464c14718d046848c32312181b0aa60441a58d5496e3272dd0d7c4f432201e8c8406e332,
0x4b2c3791c50de09260ab24701fc2e035218b82042e63242c38dbc6fe3291908a486221940b780c4b223772c08da48fa3681c48d886f235a2e28cb0b6a3342600d5c96031f2b10d9c6a81282ab0d9868834122f82a48b00ee22982e427435113d0c8800a3250038ca821e32f38f8cc02863201098cc407032b01e8c844fa328,
0x4280174198825c8540a00830dc400400e38f8cc000a3250038ca8000315193802065238c1230cf82e43521218c702de38a0b88e2c4f432213e8ca007032b01b8cc807a32100005d82e813f18f80380060a0004836885609720d85dc20c00b08683342120960858d3448e11a18d8cd4abe0941ab8d6498632d1930a58b8c365,
0x420e23208588fc21a1c720d036882c2ae215882401032918b81b464c1471230c8c48606c2a9811069635525b8c9c6280fb2dd0d7cb0836b1bf0c909020520b90d4862628c0b88db0b0636a1bd8d74b6e3262590d4cac43671a304902de33f22f83408940cf09e0c7427e31f13d0c8821e32f01b8cc807032b13e8ca0000176,
0x412845909415742523571ac8d546ae4c319693046585c61b297106c431a0f80c501f638a1bc0e206ea58a1b996106d648e04d123027848709d120408c17419889e864471f198001464a00719500dc66403819580f464214319009f46500000bb050063e1780850ce083e19c0878cbc00031b1910c8062c00918e802c2121c1,
0x470a17618e00004ea31f1c205d86380001398c747201741a909186b016f1c685cc71e1711c7090465c14018f89e864427d19400e065603d19080002ec31c1b8800801c00918e8c5c1025871b7841c66c37f1af882c6665bb1938c8423632303a92d86aa24619f0d280c824318e113807c13e1a884f415013b077116c1bc55f,
0x231e1398c744f632213e8ca04f232113b8c804ea31f0000c7071017618e00004f63221c385d863800013c8c8470c17618e00004ee320]
def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 13 c_P (by decide +kernel)

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 4 fn2 t → 5 ≤ t :=
  size_of_unsat2 4 4 fn2 rows (by decide) unsat

theorem lower_1 : ∀ t : ℕ, HasCircuitSize 5 fn1 t → 6 ≤ t :=
  essential_drop ⟨0, by decide⟩ true fn1 fn2
    (by decide)
    (rowVec 5 10) (rowVec 5 11) (by decide) (by decide)
    (rowVec 4 0) (rowVec 4 3) (by decide)
    5 lower_2

theorem lower_0 : ∀ t : ℕ, HasCircuitSize 6 fn0 t → 7 ≤ t :=
  essential_drop ⟨0, by decide⟩ false fn0 fn1
    (by decide)
    (rowVec 6 4) (rowVec 6 5) (by decide) (by decide)
    (rowVec 5 0) (rowVec 5 6) (by decide)
    6 lower_1

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [Gate.mk GateOp.and [1, 4], Gate.mk GateOp.or [0, 6], Gate.mk GateOp.and [2, 3], Gate.mk GateOp.or [2, 3], Gate.mk GateOp.or [5, 9], Gate.mk GateOp.or [7, 8], Gate.mk GateOp.and [10, 11]] 12

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 6 fn0 7 :=
  ⟨wit, by simp [wit, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_77466__k7

theorem PEqualNP.Outside.V_meta_77466__k7 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18369895542418373280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18369895542418373280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_77466__k7.upper, PEqualNP.Outside.V_meta_77466__k7.lower_0⟩
