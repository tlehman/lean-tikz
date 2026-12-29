import LeanTikz

/-! `#expect "checked" in diagram ...` runs a diagram and fails unless its status is that. With
`only "ok hole"` it also pins the state of every item, in order. The messages are consumed. -/

open Lean Elab Command

syntax "#expect " str (&" only " str)? " in " command : command

elab_rules : command
  | `(#expect $want:str $[only $states:str]? in $cmd:command) => do
    let old := (← get).messages
    modify ({ · with messages := {} })
    withScope (fun s => { s with opts := Diagram.diagram.json.set s.opts true }) <| elabCommand cmd
    let msgs := (← get).messages
    modify ({ · with messages := old })
    let mut seen := false
    for m in msgs.toList do
      let t ← m.data.toString
      if let some i := (t.splitOn "⟦diagram⟧")[1]? then
        seen := true
        let .ok (s : Diagram.Spec) := Json.parse i.trimAscii.toString >>= fromJson? | throwError "unreadable report {i}"
        let got := " ".intercalate (s.items.toList.map fun i => (toJson i.state).compress.replace "\"" "")
        let text := "\n".intercalate (← msgs.toList.mapM fun m => return (((← m.data.toString).take 1500).toString))
        unless s.status == want.getString do
          throwErrorAt want "status is {s.status} [{got}]\n{text}"
        if let some st := states then
          unless got == st.getString do throwErrorAt st "states are [{got}]\n{text}"
    unless seen do
      throwError "no report\n{"\n".intercalate (← msgs.toList.mapM (·.data.toString))}"
