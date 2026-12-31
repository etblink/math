import diagnostics.Fixed52ExchangeChunks.T012
import diagnostics.Fixed52ExchangeChunks.T020
import diagnostics.Fixed52ExchangeChunks.T033
import diagnostics.Fixed52ExchangeChunks.T034
import diagnostics.Fixed52ExchangeChunks.T045
import diagnostics.Fixed52ExchangeChunks.T054
import diagnostics.Fixed52ExchangeChunks.T060
import diagnostics.Fixed52ExchangeChunks.T077
import diagnostics.Fixed52ExchangeChunks.T080
import diagnostics.Fixed52ExchangeChunks.T088
import diagnostics.Fixed52ExchangeChunks.T092
import diagnostics.Fixed52ExchangeChunks.T112
import diagnostics.Fixed52ExchangeChunks.T116
import diagnostics.Fixed52ExchangeChunks.T121
import diagnostics.Fixed52ExchangeChunks.T125
import diagnostics.Fixed52ExchangeChunks.T136
import diagnostics.Fixed52ExchangeChunks.T150
import diagnostics.Fixed52ExchangeChunks.T152
import diagnostics.Fixed52ExchangeChunks.T156
import diagnostics.Fixed52ExchangeChunks.T168
import diagnostics.Fixed52ExchangeChunks.T172
import diagnostics.Fixed52ExchangeChunks.T186
import diagnostics.Fixed52ExchangeChunks.T190
import diagnostics.Fixed52ExchangeChunks.T197
import diagnostics.Fixed52ExchangeChunks.T198
import diagnostics.Fixed52ExchangeChunks.T204
import diagnostics.Fixed52ExchangeChunks.T212
import diagnostics.Fixed52ExchangeChunks.T216
import diagnostics.Fixed52ExchangeChunks.T236
import diagnostics.Fixed52ExchangeChunks.T244
import diagnostics.Fixed52ExchangeChunks.T248
import diagnostics.Fixed52ExchangeChunks.T252

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52ExchangeChunks.Shard2
open OAI.BFSSQuantum FCP.BFSSFixed52

private theorem invariant_append (bs cs : List (Fin 256))
    (hb : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords bs) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords bs))
    (hc : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords cs) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords cs)) :
    ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords (bs ++ cs)) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords (bs ++ cs)) := by
  intro m
  unfold exchangeGroupRecords at *
  rw [List.flatMap_append, recordSum_append_color, recordSum_append_color, hb m, hc m, mul_add]

private theorem orbit0 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [45, 54]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [45, 54]) := by
  intro m
  have hp : exchangeGroupRecords [45, 54] = colorSourceBlock 45 ++ colorSourceBlock 54 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T054.block_transport, FCP.BFSSFixed52ExchangeChunks.T045.block_transport]
  ring

private theorem orbit1 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [121, 186]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [121, 186]) := by
  intro m
  have hp : exchangeGroupRecords [121, 186] = colorSourceBlock 121 ++ colorSourceBlock 186 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T186.block_transport, FCP.BFSSFixed52ExchangeChunks.T121.block_transport]
  ring

private theorem orbit2 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [77, 150]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [77, 150]) := by
  intro m
  have hp : exchangeGroupRecords [77, 150] = colorSourceBlock 77 ++ colorSourceBlock 150 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T150.block_transport, FCP.BFSSFixed52ExchangeChunks.T077.block_transport]
  ring

private theorem orbit3 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [197, 198]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [197, 198]) := by
  intro m
  have hp : exchangeGroupRecords [197, 198] = colorSourceBlock 197 ++ colorSourceBlock 198 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T198.block_transport, FCP.BFSSFixed52ExchangeChunks.T197.block_transport]
  ring

private theorem orbit4 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [80, 136]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [80, 136]) := by
  intro m
  have hp : exchangeGroupRecords [80, 136] = colorSourceBlock 80 ++ colorSourceBlock 136 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T136.block_transport, FCP.BFSSFixed52ExchangeChunks.T080.block_transport]
  ring

private theorem orbit5 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [116, 172]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [116, 172]) := by
  intro m
  have hp : exchangeGroupRecords [116, 172] = colorSourceBlock 116 ++ colorSourceBlock 172 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T172.block_transport, FCP.BFSSFixed52ExchangeChunks.T116.block_transport]
  ring

private theorem orbit6 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [112, 168]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [112, 168]) := by
  intro m
  have hp : exchangeGroupRecords [112, 168] = colorSourceBlock 112 ++ colorSourceBlock 168 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T168.block_transport, FCP.BFSSFixed52ExchangeChunks.T112.block_transport]
  ring

private theorem orbit7 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [88, 152]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [88, 152]) := by
  intro m
  have hp : exchangeGroupRecords [88, 152] = colorSourceBlock 88 ++ colorSourceBlock 152 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T152.block_transport, FCP.BFSSFixed52ExchangeChunks.T088.block_transport]
  ring

private theorem orbit8 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [204, 212]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [204, 212]) := by
  intro m
  have hp : exchangeGroupRecords [204, 212] = colorSourceBlock 204 ++ colorSourceBlock 212 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T212.block_transport, FCP.BFSSFixed52ExchangeChunks.T204.block_transport]
  ring

private theorem orbit9 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [125, 190]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [125, 190]) := by
  intro m
  have hp : exchangeGroupRecords [125, 190] = colorSourceBlock 125 ++ colorSourceBlock 190 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T190.block_transport, FCP.BFSSFixed52ExchangeChunks.T125.block_transport]
  ring

private theorem orbit10 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [33, 34]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [33, 34]) := by
  intro m
  have hp : exchangeGroupRecords [33, 34] = colorSourceBlock 33 ++ colorSourceBlock 34 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T034.block_transport, FCP.BFSSFixed52ExchangeChunks.T033.block_transport]
  ring

private theorem orbit11 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [12, 20]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [12, 20]) := by
  intro m
  have hp : exchangeGroupRecords [12, 20] = colorSourceBlock 12 ++ colorSourceBlock 20 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T020.block_transport, FCP.BFSSFixed52ExchangeChunks.T012.block_transport]
  ring

private theorem orbit12 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [92, 156]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [92, 156]) := by
  intro m
  have hp : exchangeGroupRecords [92, 156] = colorSourceBlock 92 ++ colorSourceBlock 156 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T156.block_transport, FCP.BFSSFixed52ExchangeChunks.T092.block_transport]
  ring

private theorem orbit13 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [236, 244]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [236, 244]) := by
  intro m
  have hp : exchangeGroupRecords [236, 244] = colorSourceBlock 236 ++ colorSourceBlock 244 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T244.block_transport, FCP.BFSSFixed52ExchangeChunks.T236.block_transport]
  ring

private theorem orbit14 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [216]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [216]) := by
  intro m
  have hp : exchangeGroupRecords [216] = colorSourceBlock 216 := by
    simp [exchangeGroupRecords]
  rw [hp]
  exact FCP.BFSSFixed52ExchangeChunks.T216.block_transport m

private theorem orbit15 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [60]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [60]) := by
  intro m
  have hp : exchangeGroupRecords [60] = colorSourceBlock 60 := by
    simp [exchangeGroupRecords]
  rw [hp]
  exact FCP.BFSSFixed52ExchangeChunks.T060.block_transport m

private theorem orbit16 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [248]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [248]) := by
  intro m
  have hp : exchangeGroupRecords [248] = colorSourceBlock 248 := by
    simp [exchangeGroupRecords]
  rw [hp]
  exact FCP.BFSSFixed52ExchangeChunks.T248.block_transport m

private theorem orbit17 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [252]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [252]) := by
  intro m
  have hp : exchangeGroupRecords [252] = colorSourceBlock 252 := by
    simp [exchangeGroupRecords]
  rw [hp]
  exact FCP.BFSSFixed52ExchangeChunks.T252.block_transport m

def blocks : List (Fin 256) := [45, 54, 121, 186, 77, 150, 197, 198, 80, 136, 116, 172, 112, 168, 88, 152, 204, 212, 125, 190, 33, 34, 12, 20, 92, 156, 236, 244, 216, 60, 248, 252]

private def ExchangeInvariant (bs : List (Fin 256)) : Prop :=
  ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords bs) =
    exchangeSign m * recordSum m.val (exchangeGroupRecords bs)

private theorem invariant_append_named (bs cs : List (Fin 256))
    (hb : ExchangeInvariant bs) (hc : ExchangeInvariant cs) :
    ExchangeInvariant (bs ++ cs) := by
  unfold ExchangeInvariant at *
  exact invariant_append bs cs hb hc

private theorem namedOrbit0 : ExchangeInvariant [45, 54] := orbit0

private theorem namedOrbit1 : ExchangeInvariant [121, 186] := orbit1

private theorem namedOrbit2 : ExchangeInvariant [77, 150] := orbit2

private theorem namedOrbit3 : ExchangeInvariant [197, 198] := orbit3

private theorem namedOrbit4 : ExchangeInvariant [80, 136] := orbit4

private theorem namedOrbit5 : ExchangeInvariant [116, 172] := orbit5

private theorem namedOrbit6 : ExchangeInvariant [112, 168] := orbit6

private theorem namedOrbit7 : ExchangeInvariant [88, 152] := orbit7

private theorem namedOrbit8 : ExchangeInvariant [204, 212] := orbit8

private theorem namedOrbit9 : ExchangeInvariant [125, 190] := orbit9

private theorem namedOrbit10 : ExchangeInvariant [33, 34] := orbit10

private theorem namedOrbit11 : ExchangeInvariant [12, 20] := orbit11

private theorem namedOrbit12 : ExchangeInvariant [92, 156] := orbit12

private theorem namedOrbit13 : ExchangeInvariant [236, 244] := orbit13

private theorem namedOrbit14 : ExchangeInvariant [216] := orbit14

private theorem namedOrbit15 : ExchangeInvariant [60] := orbit15

private theorem namedOrbit16 : ExchangeInvariant [248] := orbit16

private theorem namedOrbit17 : ExchangeInvariant [252] := orbit17

section
attribute [local irreducible] ExchangeInvariant

private theorem suffix17 : ExchangeInvariant [252] := namedOrbit17

private theorem suffix16 : ExchangeInvariant [248, 252] := by
  exact invariant_append_named [248] [252] namedOrbit16 suffix17

private theorem suffix15 : ExchangeInvariant [60, 248, 252] := by
  exact invariant_append_named [60] [248, 252] namedOrbit15 suffix16

private theorem suffix14 : ExchangeInvariant [216, 60, 248, 252] := by
  exact invariant_append_named [216] [60, 248, 252] namedOrbit14 suffix15

private theorem suffix13 : ExchangeInvariant [236, 244, 216, 60, 248, 252] := by
  exact invariant_append_named [236, 244] [216, 60, 248, 252] namedOrbit13 suffix14

private theorem suffix12 : ExchangeInvariant [92, 156, 236, 244, 216, 60, 248, 252] := by
  exact invariant_append_named [92, 156] [236, 244, 216, 60, 248, 252] namedOrbit12 suffix13

private theorem suffix11 : ExchangeInvariant [12, 20, 92, 156, 236, 244, 216, 60, 248, 252] := by
  exact invariant_append_named [12, 20] [92, 156, 236, 244, 216, 60, 248, 252] namedOrbit11 suffix12

private theorem suffix10 : ExchangeInvariant [33, 34, 12, 20, 92, 156, 236, 244, 216, 60, 248, 252] := by
  exact invariant_append_named [33, 34] [12, 20, 92, 156, 236, 244, 216, 60, 248, 252] namedOrbit10 suffix11

private theorem suffix9 : ExchangeInvariant [125, 190, 33, 34, 12, 20, 92, 156, 236, 244, 216, 60, 248, 252] := by
  exact invariant_append_named [125, 190] [33, 34, 12, 20, 92, 156, 236, 244, 216, 60, 248, 252] namedOrbit9 suffix10

private theorem suffix8 : ExchangeInvariant [204, 212, 125, 190, 33, 34, 12, 20, 92, 156, 236, 244, 216, 60, 248, 252] := by
  exact invariant_append_named [204, 212] [125, 190, 33, 34, 12, 20, 92, 156, 236, 244, 216, 60, 248, 252] namedOrbit8 suffix9

private theorem suffix7 : ExchangeInvariant [88, 152, 204, 212, 125, 190, 33, 34, 12, 20, 92, 156, 236, 244, 216, 60, 248, 252] := by
  exact invariant_append_named [88, 152] [204, 212, 125, 190, 33, 34, 12, 20, 92, 156, 236, 244, 216, 60, 248, 252] namedOrbit7 suffix8

private theorem suffix6 : ExchangeInvariant [112, 168, 88, 152, 204, 212, 125, 190, 33, 34, 12, 20, 92, 156, 236, 244, 216, 60, 248, 252] := by
  exact invariant_append_named [112, 168] [88, 152, 204, 212, 125, 190, 33, 34, 12, 20, 92, 156, 236, 244, 216, 60, 248, 252] namedOrbit6 suffix7

private theorem suffix5 : ExchangeInvariant [116, 172, 112, 168, 88, 152, 204, 212, 125, 190, 33, 34, 12, 20, 92, 156, 236, 244, 216, 60, 248, 252] := by
  exact invariant_append_named [116, 172] [112, 168, 88, 152, 204, 212, 125, 190, 33, 34, 12, 20, 92, 156, 236, 244, 216, 60, 248, 252] namedOrbit5 suffix6

private theorem suffix4 : ExchangeInvariant [80, 136, 116, 172, 112, 168, 88, 152, 204, 212, 125, 190, 33, 34, 12, 20, 92, 156, 236, 244, 216, 60, 248, 252] := by
  exact invariant_append_named [80, 136] [116, 172, 112, 168, 88, 152, 204, 212, 125, 190, 33, 34, 12, 20, 92, 156, 236, 244, 216, 60, 248, 252] namedOrbit4 suffix5

private theorem suffix3 : ExchangeInvariant [197, 198, 80, 136, 116, 172, 112, 168, 88, 152, 204, 212, 125, 190, 33, 34, 12, 20, 92, 156, 236, 244, 216, 60, 248, 252] := by
  exact invariant_append_named [197, 198] [80, 136, 116, 172, 112, 168, 88, 152, 204, 212, 125, 190, 33, 34, 12, 20, 92, 156, 236, 244, 216, 60, 248, 252] namedOrbit3 suffix4

private theorem suffix2 : ExchangeInvariant [77, 150, 197, 198, 80, 136, 116, 172, 112, 168, 88, 152, 204, 212, 125, 190, 33, 34, 12, 20, 92, 156, 236, 244, 216, 60, 248, 252] := by
  exact invariant_append_named [77, 150] [197, 198, 80, 136, 116, 172, 112, 168, 88, 152, 204, 212, 125, 190, 33, 34, 12, 20, 92, 156, 236, 244, 216, 60, 248, 252] namedOrbit2 suffix3

private theorem suffix1 : ExchangeInvariant [121, 186, 77, 150, 197, 198, 80, 136, 116, 172, 112, 168, 88, 152, 204, 212, 125, 190, 33, 34, 12, 20, 92, 156, 236, 244, 216, 60, 248, 252] := by
  exact invariant_append_named [121, 186] [77, 150, 197, 198, 80, 136, 116, 172, 112, 168, 88, 152, 204, 212, 125, 190, 33, 34, 12, 20, 92, 156, 236, 244, 216, 60, 248, 252] namedOrbit1 suffix2

private theorem suffix0 : ExchangeInvariant [45, 54, 121, 186, 77, 150, 197, 198, 80, 136, 116, 172, 112, 168, 88, 152, 204, 212, 125, 190, 33, 34, 12, 20, 92, 156, 236, 244, 216, 60, 248, 252] := by
  exact invariant_append_named [45, 54] [121, 186, 77, 150, 197, 198, 80, 136, 116, 172, 112, 168, 88, 152, 204, 212, 125, 190, 33, 34, 12, 20, 92, 156, 236, 244, 216, 60, 248, 252] namedOrbit0 suffix1

private theorem assembled : ExchangeInvariant blocks := suffix0

end

theorem shard_exchange : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords blocks) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords blocks) := assembled

#print axioms shard_exchange

end FCP.BFSSFixed52ExchangeChunks.Shard2
