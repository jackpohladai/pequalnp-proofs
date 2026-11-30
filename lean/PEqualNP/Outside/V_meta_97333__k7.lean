import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_97333__k7
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn0 (x : Fin 7 → Bool) : Bool := (78923873563685146450293614907979647 : ℕ).testBit (tableIndex x)
def fn1 (x : Fin 6 → Bool) : Bool := (240942580064321535 : ℕ).testBit (tableIndex x)
def fn2 (x : Fin 5 → Bool) : Bool := (536870911 : ℕ).testBit (tableIndex x)
def fn3 (x : Fin 4 → Bool) : Bool := (32767 : ℕ).testBit (tableIndex x)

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
0x40000ac00002ac00011c017800000000000000002360aa000000000002e0000000000000000010823404108c82a4230000000045c22c0a8000000022a02d00000000000a700000b00001140200298226000000044814a01f00002900c601e0310000222110087806421c10d030828c0c005f00e8054002004001800800c01c,
0x40cc00000002c000000000000c0264131098000000000009784b825a12c000000000000003282bc0000000000000000064000012000000009584a808e1290940000000000000000008c0450000000000127093011024a0000000000248123091010c0000000000000242000000000015c12008f847800000008e82b4000000,
0x427c0b9000000000000000001b400002009e82e000000b05b800016c000019813016a13c09d80280000b4000000027404b0190128062000000000027206c03581a800000000004e01660b2000000000000005884dc00013600000000000690340000000000000000026a00009a04cc000000000019c0000490000000000000,
0x400000000000000e20000a40000000000000000000004e00002fc17c0000000000000000038000017a147000000000000000000d8000146037803000000000000001780000000514000000000000000004d00002ec288000000000000000001a8000174143000000000000000001b80000210a1050401214009f8000068000,
0x40000c8063831818a00000005442a0000000000018814f000000000007700000000000000a7000000000000000000ec00000000000000000000000000000000000029a0750a6052c000000000030c18414a01200dc04602200001d0000000000000000000000000000e6000000052400000000000000000720000304180000,
0x4000000028000000016700000000000cb0b300002ca000000000007000000000002c800000001e42c600000005880000000b08580000000000000000004f000057c2bc15d0ae00002b615a0ac85600001570ab00000000000aa8550000000000032800000000000002a60000a9000000007800000000000000648000000000,
0x40000000bb80000001760ba85d02e6000000014c19e1720b885c000007e000000000000000000000fa0000000000000000000033800016f000000000000003e0000000000000000000007b00005b8000000000000019a0000b6800000000000000680a40cc0b605ac2d400003d05a4000000000000000005100000002d0000,
0x4000000000000000000000000001a400000000000000000000000000181000000000000000000000000000c00000000000000000000000000005fc000000000000000000000000000fe0000000000000000000000000017e0000000000000000000000017d068800000000000000002f80000bd83400000000bd05e42f0000,
0x40000000c501541a8000000000010200000000000000540c480e4000000000020000000000b80000000000c4061c30c185000000000000000000000000000000000000184000000000000000000000000000c1800000000000000000000000000000000000000000000000000000001a600000000000000000000000000182,
0x41be000000000032e19606f000000019500000000000000ca037400000004480e80000dc06d800000000006d064c0000000000000000088000000032400000000003220d90438000000190000000000018f06c02180000000c7035c0000000c682140000000000210318000000062c1060d600000001aa0820000000000056,
0x40001a600000980000000d280000001a4047068c1cc1a200006840000000d0067c1ca19e0ce800000000000006701c80000000000336025000038c0000e20468668000000000000000000000000001180000000664000000000000000008b00000001c20000000000000198070000000000000000000000000000228000000,
0x41260000000000000000000000000009200000001d2000000000037000002c00000001b700000000001b600002440000000da80000001b40d986c81201b100000000000000d8000000008f000000035e000000000035c00002b80000001ad00000000001ac00000ec0000000d5800000000007406a81ce1a90d4069c000000,
0x401a00000003bc000000000070c036028000000038400000000000001c100400000001c000000000001bf0df003c00000007700000000000de82581da000000000000000000000f404e00000006f00000ec01e03ac1d40000000000000000000000012a00000006ec000000000000000009400000003740000000000372000,
0x4396000000000000000002d00000001ca00000000000000e4825c0000000000000000000000000007e00000003cc00000000000000000590000000390000000000000000000380000000f200000000001c707883c00000000e30000000000000000007c0000000714000000000000000002900000003880000000000000000,
0x400000000000000001da00000000000000ec800000000000000003b000000000000000000eb800000000000000000001d60000000000000000075400000000000000000000ea000000000000000003a61d200000003a21d00e7873839a00007a0730000011008026800000004c800000000000000000000000000260000000,
0x43e61f207d03e43e209c0f803e01ee05c07b006001c1ef0f700ac3da1ec0f580000001ea0f487a03ce000000079802c00501507940b609b0f203d43c61e20000000000000000078400000000000003c000000000000001df0000000000000000077800000000000003ba00000000000000000ee000000000000000003b6000,
0x414009f000000041020708482780bc00002e842020e10604e8000000000103000040a20400000000000000000000000013082880c404201100000000000000000000001ff0ff07f40001fc0fd80003f400000000000000000000000024104081840820210007f83f81fa0fc07d87e43f01f70fb000000000000000003ea1f4,
0x883021810b0000000000000000000000000000000000000000000000000000000000000000005102840000000000000000000000000000000000000000000000000000000000000000021400000000000000000000000000000000082c00000000008280000001048000000014]
def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 13 c_Kw

def c_P_0 : List Nat := [
0x43a84be10680005842130e992f841a00016008483a24be106800057c2110f6177c41800010188403d65df106000027620f0f5177c41800003588383c65df106000097c20d0f092e839827807112f43c400604d0aa83764bf07a15e80540380f28b703965ac0f681a83d24b30e692d439c4b70e792e43a04c10e90000bbe20c,
0x41e84be10680005ba2200f012f841a00016d087c3be4be10680005b021e0ef12f841a00016b08743ba4be10680005a821c0ee12f841a000169086c3b64be10680005a021a0ed12f841a00016708643b24be10680005982180ec12f841a000165085c3ae4be10680005902160eb12f841a00016308543aa4be1068000588214,
0x4584213035883857c2112ef88305ba22000016b43f22220070e2001206c00084b800006701e04d43f81330fd04c43f244f0b904e40b613700b95e805406900811b041a2c010901ac41c13b1078af84225df1060b744400002d687dc44205e0fe861c3f61860fc86143ee18410083d83fe0f52bd00a840621000016b48d820d,
0x400013300404c413a12f02e8e3c01806c000819c0781350ff113c2e813902d84dc02e57a01501a402046c10687dc4421f911104ec41e2c610a81ac41c2be108977c4182dd1100000b5a1fb111800026200a097817471600703600040ce03c09a87f42661fb22785cc27205b09b805caf402a03480408d820d0fb888427620f,
0x44185ad11200004002230f416b44480000e788883ce5ad112000020e2210f316b444800001c883400013500584cc21013104e84bc0ba39700301b000206701e113c2ea1fc02f07ec4461f911107dc44206900811b041a1ff07a84dc02e20107b04e40b657a01504ec41e2ce10c81ac41c2be108880c4202dd1100000b5a224,
0x452206c1c5801c5260331c6809c0d801201c883420e2212d68890bbe20c100088c588214161084c000139082071c44c00308183f02021f807f87d81fa1f50838884b5a22400000e82081c511280703960ce0e485c438e1700e285bc39e222000073087421002f07fc2081fd10107ec4021f910007dc3fe138102080c4205df,
0x41fa0471b081586be03a01a001406e0e708183f82020fb214059c84c166212059007601314a81b471e00c14b80d072202814c813072603d036004820e22101c8834b5a2242ef8830400223165085c5902161630854000139082072444e0251ad011006800507e000c06e08d08183f42020fa07f87dc8441632100584076013,
0x412436902b8d9c12003400280dc36410307f90d02dc4300b690b82d842c06587280381c9113871c44c1c5112873401a1050f700ec02629d01a8e5c00c29f0378e640b02a10268e6c07c2a50388e7c0b206c009041c44203910696b44481cf111177c4182001118b5843a2d210d8b404342ce10c800027257b114000c1fe0ae,
0x485a429211908427222900d800c1b20091028ccc15000000309ac32800406688a00281990ad065c2b21950ac064c2ae0000cd102044c22609b881c0d80122bd88a0bbe20c100088c0001fe09c873044e01c0e5840c3921020e3840438a100082080cb5a2240e788880001360ff15e839822600184040ce0ff02403f415e36d,
0x471600709d883c58421300004e04be1f80fd07f03ec06d115000c20602f08081901fa04407f810c6ca08f1b081586b60251ac839406800501b823420a01114e80d453204c14980cc52206c01d804c72e0061c980f471a0271c5801c0d8012083888407220d2d6889059c219165085c588214161084cbbe20c100088c0001cd,
0x42f84500bd0aa80762900468a381c8007014834c008408113066c02a3560210dc80d213b1078b744402d610e8af842206b10708004460002bd09ac27026112f90841fa03711408a032a09b06600080120d4068828c19e062065818400e029069801000057a135897c008327115800026e01f09a8818266108098827425e05d,
0x41fe10507e827020a09e0e285a438e16a0e485ac20e22100010b439400901d88a80040cb00f03442360cf0170ca410633b07000200360030c4833403a32711580141c227906089c817e13600004d409413301884c409212f0180e9413239e0e40e1804c06600081b445406900807dc2f61fd0bc87ec2f01f90bb91b002c452,
0x409613505a04cc27613109d0e2045606b1070b744402be10884ec41e00001d04104b841e09c01b045800307e81a420612308084881fe1211b980ec6ac19f01b001406a19c155805851c0cf23680408a00ed03400040ce095083888407220d100088c5ba22016008480d620e00000e820841e0360e20456003081841c202106,
0x44b4053192006064605f082804407220d16e888057c2112ef88304002232d688900001cd00480e88740cb116000026a00b099802026200a097802426e09f1cb801871e00c1c5801c71200e03608b027620f167086458c215161084c580212000002407410412e107827022b00081a401e0670130e9004238701804b8000137,
0x4266008098802825e00909b827c7480f31cb801871e00c1c5801c71200e1c383b007220d09d883c5ba220167086458c215161084c58021215f084400000921d00e883a06d116800819e11f066847819611d00003481a0340115801406a0e901b838c5540c214682cc7480f31c383b00d801209c08ac83e15f20e01384ba054,
0x403a32305110ec0a410711080e441a2001118b744402c210981ac41c13b107977c4180000e680244f010401d033445e00009a8128266031098812425e0301c300980cc001034803c26e14909c804827620f15f08440d620e16e8880bbe20c100088c0002780360e9445c00501a83a406e0e3155030851a0b309c000026a00b,
0x441a2001118b744402cc10c0b1842a06b10704ec41e5df106000039a26b004841007423000183fc0d4103093040424a0fd0920dcc0763580d180d800a0350d08aac02c29006811b40204520df81a00020670de8e2c27813600004d404613301b04c404412f0108e9445c13900901b445a4210b1107009c25f06a09680a6326,
0x438a45607701a000206700d0e5428838f0a084d800013501184cc06c13101104bc0423a511704e402406d11690ac2d04250b290800f041c02709a43242630c6898031625e04089680a633008b0ca807e3290888c9c0c432303003380040cd117832c45843b02909e4048340115834c00857b0068344080333044041c442039,
0x400e02920408983360151a008a81a600400015e801027811588ac1a20ad000034868022a118041402203b115072c19c43b02909e40483401158344080333044034c00857b00689a80a25ad112000039a42d00488a000610103583fc0d410309703f445037301d8d8835e03600280d43502ab00b0a6830029403f11b402045c,
0x400a3ea01d032c46000009b84e426a04a09980c426204909780c070c02603300040d200f1d208b027201209d883c57c21103588385ba2202ef883040022300009e44b406c117800026e0c109a808c266036098808825e02109d883c00027909c0e90458002067846019a0a8065845c0000d20680ccc44c01b001866400a0e1,
0x400013500584cc01013100504dc06412f0048e5c00c3910140e3c01838d0138e2c00e38900701b045e426027908806e41e0b009901ae260041097010025b01c0cb005632800f0c9003032302f89e045657b0068024450105008841c44203910684ec41e2ce10c8b2042c2c610a8b104282c21098b004245ad112000039a42d,
0x401c428028108806e42003c01b045e26606c098010425e02a896c07032e0160ca014832600e8c8c14427811595ec01a00911404ec41e2ce10c8b1842a2c21098b004240000e690b400a3ea06688c40060ff02284040c60fd021040c05e35b0128d7c0743570ce8d9411e03400280dc33c29d01a8a5c0682930198a3c16a138,
0x445043003d09b832c3fe03b83344623eb03a066002819b00a865418a193062065c18c3fa06d89a80a2333113034c00857b006841c44203910684ec41e2d210d8b384322c810b0b1842a2c21098b004245ad112000039a42d002834007422900004d401613300404dc03e13100504bc0121391148e5c00c38f0060e2c00e389,
0x40900fd023840408c1030178da40ae35f01d0d741cc36504780d000a0370738a8409a29d01a8a5c06829503684e000013500584dc04013300404c401412f0048e6c07c3970030e4405038f0060e2c00e389007109809e42406501b045e26406b898810825b01c0cb014c32a01f8c8c0c00ce001032c46010500889e0456009,
0x44b422f03688c007422906688c47d60740cc005032e0c60ca83143260c41fd036c666226069801033601513501444f022b2bd8034012228000073485a00506808c80001370a284d401613300404c401412f00484e40263970030e3c01838b0038e2401c13b1078b384322c610a8b084262c010900004d603b03688c00060ff,
0x47f240514b0a6854c03a06588c40040cd016032c05632f0430cb410a26705d099417200006903400063f51fb833872039209b88a003600306c8014464333113034445200911409a80a2007014834c00857b006800039a42d11800503321f40cb87cc32a1f20c987c433601500015e80100d1114800819e060065817c644038,
0x441a5ad11204ec41e2da10f8b6043c2ce10c8b304302ca10b8b2042c2c610a8b084262c0109000039a0d0001865c46400307f84b02060b0080818c1fa0471b182386de0931af80e806800501b86ac86c07c21501e484c04f13a02284d008713202146780aa198029c65802b082804420e22101c8834b5a22400007340063f5,
0x402203b0098aa40e62a70390a6c1762990260a5c06813800004dc45013500584cc01013100504bc0123a304c0e8412e3970030e541de39301e8e4405038f0060e2c00e38900701b045e25b03f833c1f24060aa90102a63f80a80fd81863f403b0fac296278115802407226b00c90b4460333113034c00857b006841c442039,
0x444813b1078b504382ce10c8b304302c610a8b104282c21098b004240000e6834000619511880081960f706787c019a1ef069801000057a068002032622800183f425610309b84041640ff0588d8c11c37104a00d000a0370d690e00fa42a03c90a00a027604589a010e2660430cf815833008a8cb80580cc001032c462105,
0x40f642a03c908806e1370a384d401613300404c401412f00489c011226804389801aa39d04b0e5c00c3950778e3c01838d0138e2c00e3890070ce01523300538ca003c06c117832800425b03f83341360cf07c10002a23f80a78fc00ea3eb0a509e045600901c89ac03242d1180ccc44c0d300215ec01a10711080e441a5ad,
0x401238900704c401438b00384cc01038f00604d4016397003041c44203910696b444813b1078b384322c610a8b084262c01090b6043c2d410e0b404340000e6800c7fa40120281b4196218001840425a10309a03fc08a0fd0220d8c11c36b0488d6c04a03400284140220370d280ec0262a30380a6c17629301984e0000432,
0x442a2c21098b004242da10f8b504382d210d800039a0031ff900480e06d06688cc0060ff099840426c10303283f415e36b0488dbc12636704800d000a10500880dc36a03b0098a9c0e42a30380a7c0de13800010d80f843203d84dc17842e06609d011427004489b01b833c0550ce01523340208e640b039d04b0e8412e12f,
0x40cc0ff0240dc412836b0488da40ae03400284140220370db80ec0262a90398a8c0e02a102684e000043803e90c80f613705f10c00f427604589c011226e06e8cf815833808d0cd805a39b01f0e7412c3a304c04bc01238900704c401438b00384cc01038f00604d4016397003041c44203910696b444813b1078b384322c6,
0x445e25b03f90182ac4040aa10081924000a90ff80ee3fc0640fac0e819800a0654462193114065c46400200d89e045600901c8ccc44c007014834c00819b00a95ec01a26b00c90b446010711080e441a5ad11204ec41e2da10f8b6043c2d610e8b384322c610a8b084262c0109000039a004068087000610105903f4264103,
0x41620fd09a840c0d01010338dc412836f0498db412403400284140220370dc00ec0262a90398a9c0e42a503884e000043803e90d80f813706010d019a27604589d011427206f8cf823833c0558ce805c0ce00103344660cb10c04d401613300404c401412f0048e8c1303a104b8e7c0b23970030e3c01838b0038e2401c06c,
0x440022316e888059c219035883827620f2ef88300001cd06888b4006101083040c20e0ff08283f413810504f041c4420000e500243881c60e400ec43e01309c000026a00b099802026200a097802407422d09b827c72e0061c780307160071c4803827620f167086458c215161084c580212000002483a43a03688600060ff,
0x46e603b1b206cc06c005082804407621f01a86c055601614e03448da01022f03c40d000103383c072e06e09b000026a02309980d8262022097808474a22e09c80480da2180e4857438e15c0e2856c87605220e01384f202412d014c010229191843068022a0698010af600d0e5832c4d601921688c020e22101c8834b5a224,
0x446000410e034445a0000e68a4852c03507e887c00013703704d409413301884c409212f0180e581e038601301980020690078e9045813900909ac03242d11809e0118340115034c00857b00680104380d111684ec41e2ce10c8af842206b1070b744405df10608004460000e681b043000308184e020213107f84c01fa12f,
0x465208219381544ce05013080dc4be078214815884602521083946c00ae1ad01146b00430698010af600d00208701a222d000073452029214c00d41fe22f00a06540ea19703b0fc43143f50c7098406e265027908c04a42701d0d7808e35a022066c02a1931140024072333113034c00857b006866418e3fb06d09ac03242d,
0x44300391068b5843a2d210d8b404342ce10c800039a03a09c840c44c0140ca853832e14d1fb86407e618c13381404c60ca214815884a0e61b001906b80460cd805432622800480e46662260698010af600d0cc831c7f60da135806485a23000208701a222d000073452829801a8404462002067845019601e066807465e0d8,
0x445e0fd10f841c4420000e6841052029214a0a5853010201a88c00040cf017033405a0cb0208cec32e3370ca8cd432627306689bc0f426d06610d412443102b90bc12003400280dc36236c0340da00cc3660328d9005e0d300215ec01a00410e034445a29d01a8e5c00c29f0378e640b02a10268e6c07c2a50388e7c0b206c,
0x40001cd09b88980060fd021040408c0ff0218d5c1c835d0d48d6434403600280d44601031130a6409829701a0a540da2930198a440d828f05a8e2401c38b0038e3404e38f0060e4405039301e81b0430105008841c44203910696b44482ca10b8b2042c2c610a8b104282c21098b004240000e680e827221f00184044620ff,
0x407601309c000026e22609a802c266008098802825e0091cb801871e00c1c5801c71200e036086027620f167086458c215161084c580212000073443800206780fc19a01d0658060656084193815464a08013180804be01f12e80c81a60042bd803400821c06888b471200e1c5801c71e00c036086058c215161084c580212,
0x407e0cd00e832c03032b0420c9c0aa325040098c04025f00f897406413600004d401639700301b00020690078e904582780460d00454133004019c03413100504bc01213910804ec41e2ce10c81ac41c2dd1100b1842a0001c70e2871000506803484182270ff841039a21c2ef8830000139108084039a21c00010e843021f,
0x40da0061d2008c72c00b09a000026e03212e034c4f202400408a4af605a06984646800ad199010064a110097802459c21909c884027620f00004c8260388068883004800811489e01180d01060d0045457b02d034c43e0001c70e2871000511300e07d614c12d06203341e40030268af40041918434000005069887c0040cf,
0x40ec19503a8ff41b83f50428fc41aa3340208cb005632800f00003340030c909804c826c065887c0040cb030833c21e0cd0870c98102324069897c03e25d01904d800013510f802045612f004834441813100515ec0b413910804ec41e0000990e287100d213c089c45c06d0030e900463960058b3843200013c04d443e22e,
0x400e0291a008a8af605a033806825e00900288981a220c099802026200a09c884027620f16b08745a421b168086859c219165085c59021616208500d620e16e888058c2150000e3871438806908b402819903b865c1863ff06e8fdc10c19504d8cd805a32e016066c02a0002bd002000619213309b819a22900a0664190197,
0x459c21916e888027221009d883c58c2150000e387143881060324330014201837c32e0f90ca83e067402e067000819a229065887c4e60c013782f84da0bc13382e84ca0b913084f426c00009a802c73e0591cd80f87320581cb801872603d1c880a071a02703600040d200f0c988a000401b1d208b001202413c089c336015,
0x44560d300215ec02e263010097c03e13600009e445812f0108e9401e06800081b401c13505a0e2041813100504cc01006700d04e442013b1078b7444006b1070b004242c610a800071c38a10f80040da006034803c72c00b1d208b026800013c038826e0170030268af400406908b425e00909980200ce01a09880280d620e,
0x420a12a08184a41fe12807e849c6e60ea1ae069c52807e22b03b855601623680404c602009b000026a0b7099802025e0b6098808874a00f03400040ce01a036801c71421f0838884874218161084c0d620e16308545ba22009c884027620f100088c00038e01a88300040cd05283441460cf031032c0c232a06b0c98102008,
0x467402e06700081a21130668294196112195035801022b0698010af6017131808006e0eb09b000055601613c88b0262022236804074a00f03400040da00709a82dc25e0b61c5087c0ce01a099802020e2210e6887007220d100088c5ac21d21d086027221009d883c5ba2200358838584213163085400038e113000c20206b,
0x4272210099889800013611400040d200f03380987480361c380c40d620e036889c5ba22015f0844000133113003058c2151c7089800006d113850071c22600004d443e13f1c7089800013110e84f871c22600004bc41800308181a020206707f82841fa0a01b686e420a09e01d001406a20c15206088cc1c91cf82fc4e60e0,
0x437819200a065441032400c114419e199105065c4120ca0010a3c3401c404e03442140cf050033421235602104140b81361140b0042406b10701b444e57b106066c43a1cd10e08004460d310780000760fd10f8054af620c000066c43a0042bd88300000d3107805c26c22800015ec41800009d883c26a21f098887425e20c,
0x44dc0bd13002e04f222c1cd03c87181c11d2803c0d000103386f88c60d222a85f48a60d015083a05261a614886901a210b06782846d00481ad01146b004308281701a620f2bd883026c22809c88405a421b16208505ba22003588380da227161084c4002230e6887000003b07f887409638807689740a806800080201ee067,
0x44562660a189902842791160e483883900e18e9401e068000819c38445b0bf91642fc45703f0a6435c2970d60a543540d11058d800c835e0318d7008c10502e034c41e57b10604d84501391080b2842e2c810b0b7444006b10701b444e2c610a88004461cd10e0000076101109800819601e06680b465208319b837801022b,
0x438c4690c1918c1a44610c0917c1a22a70dd0a841d029f0db0a7436836e0580da00cc3660328d9005e10200184044260ff10e83f443e10502e034c41e57b10604d84501391080b6043c2d210d8b404342ce10c8b7444006b10701b444e200111841c4421cd10e000007621500103340580cf053032c05632f0c88cb431e008,
0x442e00501a83a806e0eb01c883407621521d086000037315508580381cb07f87241fc1c707e87141f81cd10e073c4445ad11200ec42a000081884c0040cf055833405a0cb020834408033d0cc0cdc1bc3350ca0ccc11000811589d029026e05e89b028c26a03709e44583a00e50e681e43980e38e581e23a500781a0002067,
0x4af620c09c884026c22816e888058821416008480d620e036889c4002230e6887000010407f886045600902a09e445825c0258e9413238804a819800206900811b002c2aa10b0c900300ca00103442140cf050033421237203495ec41813910804d84502dd1100b0042406b10701b444e200111834c41e1cd10e00002080fd,
0x46e406b1aa848020000307f88601fa2170e2889407220d01d885440022315f08440d620e036889c5ba2200e6887039e2222d688902062130838884000104106000819a0a40658060652083192815001022b13c88b04c00b812e012c74a0991c6070071009503300040d20102360058554216068842c19e0a11b901a81a620f,
0x100e073c4441c5106871c41c1cd10e072c4201c910780004181032d6889020820c000072c4201022d6889020820c000072441e1012d6889020820c000071c41c1002d6889020820c000071441a00501b866c06a19a14605d889c03c03300040d201020e85788d80160e500705542160e483ec38e0fa]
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
    (rowVec 5 28) (rowVec 5 29) (by decide) (by decide)
    (rowVec 4 15) (rowVec 4 0) (by decide)
    4 lower_3

theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 fn1 t → 6 ≤ t :=
  essential_drop ⟨0, by decide⟩ false fn1 fn2
    (by decide)
    (rowVec 6 50) (rowVec 6 51) (by decide) (by decide)
    (rowVec 5 29) (rowVec 5 0) (by decide)
    5 lower_2

theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 fn0 t → 7 ≤ t :=
  essential_drop ⟨0, by decide⟩ false fn0 fn1
    (by decide)
    (rowVec 7 6) (rowVec 7 7) (by decide) (by decide)
    (rowVec 6 51) (rowVec 6 0) (by decide)
    6 lower_1

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [Gate.mk GateOp.or [1, 4], Gate.mk GateOp.and [5, 6], Gate.mk GateOp.or [0, 8], Gate.mk GateOp.and [7, 9], Gate.mk GateOp.or [2, 3], Gate.mk GateOp.and [10, 11], Gate.mk GateOp.not [12]] 13

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fn0 7 :=
  ⟨wit, by simp [wit, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_97333__k7

theorem PEqualNP.Outside.V_meta_97333__k7 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (78923873563685146450293614907979647 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (78923873563685146450293614907979647 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_97333__k7.upper, PEqualNP.Outside.V_meta_97333__k7.lower_0⟩
