/* Written by `tyc build`. */
MEMORY {
    FLASH (rx) : ORIGIN = 0x08000000, LENGTH = @FLASH@K
    RAM (rwx) : ORIGIN = 0x20000000, LENGTH = @RAM@K
}
ENTRY(board_reset)
SECTIONS {
    .text : {
        KEEP(*(.vectors))
        *(.text .text.* .rodata .rodata.*)
        . = ALIGN(4);
    } > FLASH
    .ARM.extab : { *(.ARM.extab*) } > FLASH
    .ARM.exidx : { *(.ARM.exidx*) } > FLASH
    .stack (NOLOAD) : {
        . = . + @STACK@;
        . = ALIGN(8);
        board_stack_top = .;
    } > RAM
    .data : {
        . = ALIGN(4);
        board_data = .;
        *(.data .data.*)
        . = ALIGN(4);
        board_data_end = .;
    } > RAM AT > FLASH
    board_data_source = LOADADDR(.data);
    .bss (NOLOAD) : {
        . = ALIGN(4);
        board_bss = .;
        *(.bss .bss.* COMMON)
        . = ALIGN(4);
        board_bss_end = .;
    } > RAM AT > RAM
    board_heap = .;
    board_heap_end = ORIGIN(RAM) + LENGTH(RAM);
    /DISCARD/ : { *(.init .fini .init_array* .fini_array*) }
}
