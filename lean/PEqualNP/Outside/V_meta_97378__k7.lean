import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_97378__k7
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn0 (x : Fin 7 → Bool) : Bool := (113427469112207438297876078046543314943 : ℕ).testBit (tableIndex x)
def fn1 (x : Fin 6 → Bool) : Bool := (4278471758935935 : ℕ).testBit (tableIndex x)
def fn2 (x : Fin 5 → Bool) : Bool := (56098815 : ℕ).testBit (tableIndex x)
def fn3 (x : Fin 4 → Bool) : Bool := (8191 : ℕ).testBit (tableIndex x)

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

def F : List (List ℕ) := enc2 4 3 (rowFun 4 fn3) rows

def c_Kw_0 : List Nat := [
0x420a0a701e800000010402f840c204000000000000000000000000000000000000202000000000000005e03a04001fe00000000001fc0fd00000000000fc00000000000fb00003e80000f9039829814a00000000001f000000000001ee03c00000000000f600000ec00007202e8290146071012803800400a001800400c005,
0x42200000000000000000000018800010f0870000000000000043400000000000000000000860000000000000000000010b0000000000000000000004c0000000000000000000000000000000000000000000000184000000000000000000000001d80000aa08501d40c00a905400002121080838418000000000000007c000,
0x400011a0000000000000000019000007c08c800000001800000000f600003d02c8000000000005c000000000010003c0b105802bc15c00008c02b40f201605601e0000000000000022e11601f800000011500004500c600000000000000ab03b844c2240000000000000000000000000000000004440000000000000000000,
0x400000000000000000000000000000000000000000012100000000000000000000000000090000000011f000000000000000002d00000000138044000000000000023c0000000000000000000000000011d0000000000000000000000000008e000000011b000000000000000001040000b303e80000200000000000000000,
0x4000000000000000000000000000000000000000000000000000000000000000000000830930494248000000000000000000000000001230000000000000000000000008205e02ec17400000004880240b9000000000000000000000cc02404080000000b80000000000065011820016e0b600002d400007f00001f805a000,
0x4000000099000000000000000000000c30988000000000000000000000000000000000000000308260000000000000000009784b800000000000000000c1060021c10c085042000025a12c09584a8000000000000017e000000000017c00000002f42520000000000000000000000000000000004a00000000000000000127,
0x4000141017800028013f09f04f42780000000224192088064031c00013b06300000000000000000274042000000027200000000b82700c509b8000000000000000000000000000000001360000000000000000000026a00000000000000000000000188000000000000000009a000000000000000000001330000000000000,
0x40000000000000000000000000006000000005140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011400000000002880000000000000000000000000000000000000000000658000000000000050c00000000003280000000000000000142,
0x40000000a60330000000000000011e000000052c000045014800000014a000007c0880000190524290000047023411808b00000c400000000000000000000a3800005000000000000000000a300000000000218000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x400000000000002ae000000000000015600000000001550000000000000035033c0000000000000000000034800000000000000002a800000000000000000000000000153000000000015200000000000000a880000000000a802400000000000338000068066853c0000000000000000000000000029c000000000029a067,
0x400000000000000000000b2000000000006d83682c6162000058400000000005801b20000af80002bc0d800005742b8000000035c066000000000000001300003580000000ad824c00000000000000000d506a0248122046000000000000006983482b40d100000002b20d00ac000000000000000000000000000000000000,
0x412816b07100000000000000000000000000000000000000000000000000b50000000000000000000000000005a4000000070800000000000003800000df06f00000000000000000000168000000000000000000000000000b380000000000000000000000000059800000006e8000000000000011c1b81650000000000000,
0x401e00000003b000000000005d82ea00000000000000000000000000174004800000000000000000001730b9002c00000000000000000000b883ac1d4000000012400000000000680280190748000000097074039c00000000002580000000b803980000e507200000d604800005bc2dc00004a85b41c600000000002d8000,
0x400004d00d8600000000026000000004b00000000000000bf8000000000000000000000000000002fc0000000000000000000000000017d0000000000000000000000017c006000000004a000000000017b07685e8000000000000000000000000002f20000000000000000000000000017800000000000000000000000177,
0x4000000000000000018600000000000000c280000000000000000308000000000000000007800000000000000000000183000000000000000003bc0000000000000000000077000000000000000000aa05400000000a6052028814009e00004c8000000182010826000000000000d40000000360080302000000000006804e,
0x413809b04d00000da1950ca017032600d02d864832205a07980dc320000000016431e18e0c68000000058004001000e0000c6005431618a000000000000000000001e4000000000000000001b015c0ac000000000000018900000000000000000000000000000000031000000000000000000c3800000000000000001e2000,
0x400000007a82840e003901600000001ac03786ac1e8000000028005601c00e80a8000000000000000000000000e00441aa0d486a034e0000000000000000000069834a1a4000068c3440000d080000000000000000000000037068033e19e0ce80000000000ce066c334199000066032e00000000000000000cb027c13c09d,
0x20a200000000000000000000000000000000035c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000741ad]
def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 13 c_Kw

def c_P_0 : List Nat := [
0x40d01f60fc06bc00213500804cc0de13101c04bc05639700581b000006700c913c27c1fc03804e40b62010c984dc0181ff0c90af80a62ce07804ec06c203079177c0b006b0268b6406a4be02712ec0aa274022801802857a02c92f40ac2a602380e00ae4c102a12d40a04b302792e40a44b70288000b5a0680fb07e03f41ae,
0x498205425a814096604f25c814896e05100016b40d01f60d7000426600f09880e025e02b1c780380d8000033806426a1a522784f43f41ae09c816c26e00c15f014c58c0ef09d80d8bbe05803581345b203525f013897605513a011400c0142bd016497a056153011c070057260815096a050259813c97205225b81440005ad,
0x40aa274022801802857a02c92f40ac2a602380e00ae4c102a12d40a04b302792e40a44b70288000b5a0680d7800426201709780ac71600803600000ce01909a86902661a222784f03f01af09c816c26e00c15f014c5840ee09d80d8bbe05803581345b203525f013897605513a011400c0142bd016497a056153011c070057,
0x40b006b0268b6c1e22d901a92f809c4bb02a89d008a4bd02b04dc01800600a0a9808e13902d95e80b203802b92dc0a24b902912cc09e4b502813040a80002d686b801438800b01b000012e000819c0321350d184cc3421310d0113c2761f60d704e40b61370060af80a62c007684ec06c5df02c01ac09a2d901a92f809c4bb,
0x41da4be0d980005801b802992f836600015f06dc1e45df0d900004061b601b177c36400009d86d431e5df0d900000d61b40c5177c36400025f06cc3205ad0d70000bbe1b20c716b435c0000e786c431a5ad0d7000020e1b00c616b435c00001c86bc00213105b84d416c13305a84bc1683a300f8e840340680d784ec06c5df,
0x43124be0d980005ba1c507892f836600016d871006a4be0d980005b21c30c412f836600016b070830e4be0d980005a41c10c312f836600016807001e04be0d9800059c1bf0c292f836600016606f83084be0d980005941bd0c192f836600016406f01de4be0d9800058c1bb0c112f836600016206e81dc4be0d980005841b9,
0x4b5a1ae000073020a1c900001a409006d0500e1c16006700c81ac3682be0db80003f844e09a872000006902401b40de387057819c03206b0da0af836e0000fd11382661c700001a409006d01c0e1c15c06700c81ac3682be0db80003f044e098871800006902401b4056387056819c03206b0da0af836e0000fb113825e1b3,
0x419601b19e024001000400180781a209d06782687d60ba00380181a600300015e84e825b002064832a1cc0490cfc07a008002032800400300f03441380cf04c83340d83eb05c801c00c0d30018000af427612d80103261cb0068664258197095865425419309480003344080e5009039619f0e4867838e19d0e2867039e1b1,
0x432a1cc0c9872c4ee0231d1807c00a012204072833600713c804474a02013a808874201a2bd80305ac1c216706fc0721af16c870c5ba1c516d871000020109b81a44b61c401b03f439c05e0670008676159065806c19a02a004001000601e06882787d60bb00380181a600300015e84b60040c906504e61970e6800819a03c,
0x42061ab08081b81fe1aa08386c00001c60e407281f810401d87400d403a0368dbc2285ad0d700004e82a60e6841439e05d0680008666069065806c19e09f06680a801000400180787d60810cc003432e1cd13900b04d40261cf012872c04923381088be02f152838453a0dd01a00140760f31b684446ca10d00380181a6003,
0x4054008002000c03c3eb040866001a1970e689c805826a0130e78094396024919c08445f0178a941c229d06e8db4224365087001c00c0d300186543981930e589dc0463a300f80140244080e5066c00e2790088e940402750110e8403457b0060b583842ce0df8b643862dd0e28b6c38800010084dc0d225b01a83fc3a2009,
0x43622d90e18b7438a2db0e2000040228c09b81a44b643a0ea01088cc04a15285a873e02c21a84dc5ac1c2000080426e0690e680d44e41d302e8340004333034832c0360cf04f8334054008002065c24a00300f0fcc1043eb040801c00c0d30018000af425b002064832826b0cc87480ba0d00010ccc0d20cb00d833c13e0cd,
0x400028c15510ec2061ce017917809229d06f0e5c04c42d06189ac3a4198006865c39a2720e980d000a03b0e8041439e0fd0e700dc2b641c06007300481cb064072410e1c7063871418c2a701391a40981950e6064c3962770118e8c03e005009102039419b00389e40223a501009d40443a100d15ec0182ce0df80e435e1cf,
0x40222a90180a9c04e3860240e9404046b03591a409828d0a0041c3600390d78af836e2dd0e28b6c3882d90e1800089c20115504dc0d21d1004840402a0fd03b83fc3a237307304143921cd04409e40223a5010041c3602dd0e280004022aa09b81a44b643b08100d439e00501a83980760d71b901e06aa07401b82580721af,
0x41701fe07a0e9013006c00001a43a21360008aac06220000e019c03212f0d987dc1141310e307e41161330e387ec1181350e407f411a2dd0e281ac36813b0da96b435c2be0db80008d844e09c073801210102f83f407c0ff0310d501ae37004a8db80d403a00280d439e1030e7041439203704b073411043a0ea096803a279,
0x40d61b416c870c57c1b700001b025e1c709f896c07e1fe07a04d800213505004cc0de13101c04bc05638707487dc1141f904587ec1181fd046913839c1390d984ec36a2be0db80008d806d0e3026074a12103600dc55603110001c03fe0210fb82283f208b0fd82303fa08d16e8714bbe1b210186d800046c09c86cc28e278,
0x400057a00204103981010e4898c32c1940c9074c00006900d019c0263a005b0e1c16006b0da0b643862be0db80000d81350e880000d201a033804c7400b51c382bc0d61b416c870c57c1b700001b02661cf00001a403e0670098e8816e38705701ac3682db0e20af836e00003604c439000003480680ce0131d002d070e0ad,
0x40040cd01e032c03633c0480020008003033833c1343f3092001c00c0d30018000af427400203404c61920ca875412433f01e80200080ca001000c0ce0cf04c83340d83f3091801c00c0d30018000af427600203404c61930ea000819601b06680a8010004001819c19e1ad1f9820833000d00380181a60030cd801c1a20a1,
0x41d02ab01888000382790088e94040068000019c02613600084d43a21390d984cc39e1310e404bc38e06d0e30b1837613b0da8b7438a06b0da0af836e5ad0d70b6c3882d90e180008d838601d87302021d8002000c1980090150cac14a00000300104c6194066875c008003066002403632b052000000c00413186481961d6,
0x40000d206703406661d7002000c0d00090220ccc0e632302e000000c25a00209ac19e1d6022002013632302e03380040cd0eb832c3ac1960e986543aa1930ea09880f838e075915c11229506e07200dc0d10508d7004a007003034c00625b01f89d40443a100d09dc0463a300f80140244080e5066c00e57b0060414158372,
0x40080cd036000c0d01920ec8ccc3ae0cf0eb001c00c0d30018000af425a13a09d80080d0135876c00800306a80240883400840c8c0e200700300140244080e5066c00e0002bd09684f00d10ed000819a03c065806c6780900040010006068199875c00e006069800c00057a13a00104d60ce0c903403b200206683fc1960fe,
0x409239701309ac3b60d10ed00140242790088e940404080e5066c00e2770118e8c03e2750110e8403425b01f95ec01813600084d43a21330e784c439012f0e381a000006700981b438c20000e04e43661070d816b435c06b0da0af836e2ce0df84ec36a2d90e18b6c3882dd0e280008d838601d875807a33e0490328004008,
0x400025a08003f86aa1da00280dc1ca0350190dc022a35505400e435e0001468aa00740ff0ec801406e16d01a80c86dc1131aa817c0721af0000a3454c03a080876011043a04387303b01c803704000121030308d941c00fd01f03fc0c41050560dc012a36e0350dc81d02ab0188a9c04e4690260aa406046b0358a7005e45e,
0x410641c0ae00d800a0350190d543b40ff0ec84043b003b0eb0aa40602a701391ac0d646902601a000025b01f819c02628c017080003844e0e704d80021350e884e43661330e784c439012f0e381b438c1cf0d880e435e2db0e20b6438606b0da0af836e13b0da96b435c0002360e183b6009082842420607407e829c20e1b0,
0x41fa0a720e03586a803201a001406e1d614600b889c1ce15580c440001c09c86ccb5a1ae0e786c420e1b001c86bc00046c08000e83b206d0e600902080090e583203920870e3831c38a0c608181e01fe0ab07e81dc8760961b9839cb5a1ae0e786c420e1b00000aa820003a01b87580481cd05f872c10c1c9042871c1081c5,
0x48101ca0cd801caf600c12d007470c1db09b000426a1d109c86cc2661cf098872025e1c703687185ac1c216706fc5ba1c516d87105b21c303586d02761b52d686b800046c01d840c3a01d007e83cc3960860e4821438e0840e2820c00003b08210743ac06d0e600902080090e582183920850e3821038a08308181d01fe0a8,
0x48a20c9154025451e1601b880f86ac07510000702721b303687180d61b416d87105801b82d686b800046c01d83f43b400d0cc874832e1cd0ca87303261cb00280484e402c13500984f201113b808c4ea0221cf012872c0491d2808074601f1d080680d000003385e88ce04222f80bc54a0e214e83806d80aa1b2018440001c,
0x48d81d000001a40980670b911a004e4530650a980d42910b18dbc0c435803003f80120fd0ed040c3a01050548d542ba03a0ec8a3005c20000e113839c25a00e8e183b613600084d43a21390d984cc39e1310e404bc38e06d0e301ac3682d90e18b083721070d804ec36a5ad0d700008d81000ee00000d206b03385c08d4030,
0x411241d0eb0a941c429506e07200dc03a00280dc1ce035019041415237200a8db00ec35c0128d540be1000ee096803a3860ed902039419b00395ec01813600084d43a21330e784c439012f0e381b438c2ab0188a3005c44e0e708000381390d98b183762d60e10b7438a2db0e20b6438606b0da00e435e13b0da96b435c000,
0x429046c0e8080038c00015506d80e01ff01087f43521fb0d407e434e1f70d304e00382030db177c3645ad0d700004001c60c08b7438a46c0e800000d21b30e686583a61950ea864c3a800500909880f827201609e402227701189d404438e0758e780943a50100e8c03e3a100d01a00000d1050819c2ea1cd060119c084457,
0x433600713c80444e402c135009851802e12d0074af600c1d2825c73c17e1cb03b089c0191c3004c26c001033000026a1d1099873c2621c8097871c2720371aa817c6e011601d80606e401516d87104001c616c870c0721af16e87148d81d016b070859c1bf15f06dc2761b503586d00d21b32ef86c85541b600004040d81ce,
0x400025b2bd09d44c400413586483980a6067000867a09106680a819601b004001000601e06882787d60bb0cb00343321d200380181a60030cd801c00025b2bd09d400826b0c9065039600d0cc874832e1cd0ca87303261cb13b808c74618013a80888d40301d085fc5500e500280488d002701b00148101ca153076006a032,
0x4004004004873400025b13100181a400413503383a40f8068075c65408f199033800026206909a819c0090e6823c6560a4004001019400200180781a209c067826419a06c1f582e400e006069800c00025b2bd09880081930e58294198002195023c19601b004001000601e068827419e09a1f582e83281cb00380181a6003,
0x472e00b036073839e1b101c86bc2761b516706fc58c1bb16106e45801b816c870c5ac1c216606f857c1b72d686b85541b600004044b61cb0e689ac3981930e5801c00c0d300180004b657a13a89880081d2002002419c0030218ccc0e632302e03383a400013100181a425b00209a839a00206881c419a0a30658288644043,
0x41a600313980b44d213313183084e80412bd81683980240e5831086a093215859c84a0db21b025006800501b811854a07e14d847452a040153019027000109b80fc6b80251b104306d80760e2866038e1990e486680760181b9005470e0e91ca85e473e04b1d000cc25e0161c480282620171c5802026600f1c7803826a010,
0x4002426098907825c13703c89902a025c0470cb01f232401d0d7821403b00c0dc802a3910bb84bc02c38900504c402e38b00404cc01e38f00704d402039700581b039c0390d784ec36a2ce0df8b183762c20dc8b003702c80de0aa836c000080801439a0cb0df000819a0fd06583f01a2103067817866215319d833c0081d2,
0x453211c148818c27000121404c88400c109b81ec4cc15212f019865c0fb19300ec6c010b01d80606e40151c985e025e0161c480282620171c5802026600f1c7803826a0101cb802c0d81ce01c86bc2761b516706fc58c1bb16106e45801b816506f45541b6000040400a1cd066873000a0350b280dc2be29708d8a3c0f4138,
0x400a0cd0df00843fc02909c000426e07912e023839a1be19200e825e0161c480282620171c5802026600f1c7803826a0101cb802c0d81ce2bd805000e02812d872cbbe1b209d86d459c1bf16306ec5841b916006e000010108200141961cd006866432a19504e864c13819b0038000af40080cb034437a00501a859806e0da,
0x436413b0da8b3837e2c60dd8b083722c00dc0aa836c00008084104c61bd0de865c13c0002bd00201a21cc01087f805213800084dc0f625e033073439832601d84bc02c38900504c402e38b00404cc01e38f00704d402039700581b039c57b00a001c05025b0e5977c36413b0da8b3837e2c60dd8b083722c00dc0000202104,
0x43980cf039002408832b066833437c0cb0e68c8c2920d300195ec028007014096c3962630de800020210400287481b60340029090184037023073005229502007fc04213800084dc16435c01280ec03037200a84bc02c38900504c402e38b00404cc01e38f00704d402039700581b039c57b00a001c05025b0e580e435e5df,
0x44e81be07200d000a43906280dc08c1cc0148a540802a803287fc04213800084dc10035c01280ec03037200a8e8806812f00b0e2401413100b8e2c0101330078e3c01c1350080e5c01606c0e715ec028007014096c3960390d7977c36413b0da8b3837e2c60dd8b083722c00dc0b6c3882aa0db000020210413b06f40040d1,
0x4af427713a89c80061cd04a00d000a43702080dc08c1cc0148a540802a603207fc04213800084dc0fe35c01280ec03037200a8e8006612f00b0e2401413100b8e2c0101330078e3c01c1350080e5c01606c0e715ec028007014096c3960390d7977c36413b0da8b3837e2c60dd8b083722c00dc0b643862aa0db0000202104,
0x400657b00a001c05025b0e580e435e5df0d904ec36a2ce0df8b183762c20dc8b003702d60e10aa836c00008084103a800206881c419e05c066828c1960a200003486461d305e066001a4030ab865c13633a02f03380040d10e6065417a0cd01e064c17c0090ad032c07a4040690cf01a240606a0cf81a60d3001866c00e000,
0x46e401515506d80001010df072439a06d2d686b800003a08286f412603400290d005a03702307300522a503f0a540801ff01084e000213703e89c839a00200209d037c2760de80143a435c0128db00ec03b00c0dc802a39f02584bc02c38900504c402e38b00404cc01e38f00704d402039700581b039c0090220c8c3a60d3,
0x43862d60e1177c3642000e3000086a1390db00605541b61b906f400003b0e5802420607807f82ac1fa07708086f820a1c908386c00003720de800819e10706684181961051a0835400400400280484f211720407281a21cc1b98060336007069800c00e00600486b00741bd2bd86445541b600004143921bd0820750076018,
0x48ae08922780b853a0de148858451e15e14a859051a0d609d86d40d61b403486cc57c1b7100071800041c20f108085842409c04d806a1bd00483f407c0ff031040c1543700718db82d836d04980d000a0370b58aa00ca2a60320a940fc3a201a0e8006639f02581b006e1010df04143921070d800e435e03b0e58b6c3882d9,
0x484042c21204e026c1ce00084d43a21330e784c439012f0e381b439c13b0da800026c1380fc07d83a400109a804026600f09780ac2620381cb802c71e00e09d86d459c1bf16306ec00013809b07e03ec06d0e7000426a0a009880e025e02b09981bc0d80000fe85103f21420fb85043f614303380648be02f22983288a20c9,
0x417c0cb01e89c839a40606a0cf81a643809d066c00e0d10e6107417e25b0218c8c3a60d300195ec0b443609c833407833c068865417a40406901ac3680690d98af836e2d60e1000039a00800189d44ee1bd0e907dc28c1f90a291a80604680138aa02de2a60b700d800a0350de880038c0390d780ec39600020e10dc87241e,
0x439012f0e384ec36a00009b04e00d81d2000019c02606d01a0e1c03a3a304001ac3680690d98af836e2db0e200004b427609b873800006700981b409638700e8e780fa1360e704e436c425098098c0ce3f304110b4186421097907c25a19800689ac0d025f0a5897429419704d8ccc0e632707b0c941ea0ce00110d005a193,
0x47160081c480280d803709c071c26e1ce21c83142021be082872420e1b001c86bc0761cb16d871059c1bf16106e45801b82ef86c84001c600007344b42760da800426a010099803c262017097805872e00b1c780387160081c480280d81d216006e05841b916306ec59c1bf09d86d400013609c071c0021350e884cc39e131,
0x41b003600280d41282a60320a741662910318a3c0f43a00198e5c01638b0040e2401406c01b840437c1050e4841c3600390d780ec3962d90e18b3837e2c20dc8b003705df0d9080038c00021b04e439000908181841fe06007e81d46ca0df1ac83646ae0d801b001406a0e4154019453a0b3148818c51e07a1d100d072e00b,
0x400006704b8e900222c60dd8b083722c00dc01ac3680690d98b7438a46c0e800001a40d000289e426e1b5000019c02606d0198e1c03a3a103f84d838e1390e410dc0822750de89d836a25b0218c8c3a60d300195ec0b406b0da01a43662be0db8b643860000e680200061ce004840c0c20ff03003f40ea36506f8d641b2357,
0x420a1c908386c00721af01d872c5b61c416907045a01c016106e4bbe1b210007180001cd004073c3280ca001064801a0cd01d86542443270330fbc2980d3001866c00e0d10e60000af4008002833832c19812f06f40040cf03903340760cb01d0cac19a3270330c9411c263059097c0f625d03c8e3c01c38b0040e2401406c,
0x46d01101b3043c20400907e80f81fe0601b8038c6b216201a001406e0da21003044bc1bd0cc82f032e128067817880615819d833c550065150848053e11f148818c4e602d1d100d073617d1cc85f071600821a86d80d803709c071c26e1b513c004800800400187381a21cc00380181a600320407283360072bd81682021be,
0x40da03909b071c2721c821b81044ea091136855467810419a04000101cf16807000d61b403486cc0001cd06886f41d40660000e2416206d01c84d838e1390db10d005a272068097419633b0808c900740080e78b0037006b0da01a43660000e6832c35e00d0ca849c3261261ff85587fa15413784d44da13421885a485e168,
0x423206d01c84d838e1390db10d005a272068098429c33b0810ca01ee0cc001033c3800d10de832c35e0080e7834c00657b02d0b1037406b0da01a43660000e686f02ec0660000e4423406d01c84d838e1390e410dc08227504889942a233c0530cb01f40080e78b2037806b0da01a43660000e6833c38017b033000073211e,
0x41d838e0ba019800006d01c84d837057b0c58b3837e2c60dd81ac3680690d980000120d20d900843fc02909c071cbbe1b2082872439a1bc00015e826c1b800103340760cb01d0c9c29a325065897823025c0588e282e2388075019800006d01c8b083722c00dc01ac3680690d980000120d2067034026e1af0b9819800038d,
0x400657b0d700001a61b100315ec35c00000386c00181360d78000af61ae0e384e435c00009b06bc0481c709c072c1881c909b10d83904350db07343781c50d7873c36200009c86b80120fd0cb040c3360ff0cb840437c1050e4841c3605ad0d700ec3960000e286bc35e0cf03903440ba32b0a78ccc0d226203e09a804c396,
0x40cc1ae002001436a0030e689e017027604009d00fe27303e8e901303a201a0e8006639f02580243720070d804d835e0d10db034c36257b0d70b7438a2db0e20b643862d60e100000da1ba0e615ec35c0090dc80001a21b60e5066c36c00020406c83640d30d880000121b90e9834c36200019186e000e57b0d700003361b6,
0x200400386c00121b900286b80061af00006c40244080d909e436200000286b80863230dc096835c00000186bc0221360d78e9436600013c86c403a1360d78e1836200012d06b812e46c0e80b7438a0660d7000074a1b30098af836e0660d7000070c1b100001a436606b0da01b4374000]
def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 13 c_P (by decide +kernel)

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 4 fn3 t → 4 ≤ t :=
  size_of_unsat2 4 3 fn3 rows (by decide) unsat

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 fn2 t → 5 ≤ t :=
  essential_drop ⟨0, by decide⟩ false fn2 fn3
    (by decide)
    (rowVec 5 18) (rowVec 5 19) (by decide) (by decide)
    (rowVec 4 13) (rowVec 4 0) (by decide)
    4 lower_3

theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 fn1 t → 6 ≤ t :=
  essential_drop ⟨0, by decide⟩ false fn1 fn2
    (by decide)
    (rowVec 6 6) (rowVec 6 7) (by decide) (by decide)
    (rowVec 5 19) (rowVec 5 0) (by decide)
    5 lower_2

theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 fn0 t → 7 ≤ t :=
  essential_drop ⟨0, by decide⟩ true fn0 fn1
    (by decide)
    (rowVec 7 14) (rowVec 7 15) (by decide) (by decide)
    (rowVec 6 7) (rowVec 6 0) (by decide)
    6 lower_1

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [Gate.mk GateOp.or [3, 4], Gate.mk GateOp.or [1, 6], Gate.mk GateOp.and [0, 7], Gate.mk GateOp.or [2, 5], Gate.mk GateOp.and [9, 10], Gate.mk GateOp.and [8, 11], Gate.mk GateOp.not [12]] 13

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fn0 7 :=
  ⟨wit, by simp [wit, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_97378__k7

theorem PEqualNP.Outside.V_meta_97378__k7 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (113427469112207438297876078046543314943 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (113427469112207438297876078046543314943 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_97378__k7.upper, PEqualNP.Outside.V_meta_97378__k7.lower_0⟩
